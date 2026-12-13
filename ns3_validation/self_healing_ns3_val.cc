// Packet-level validation; topology and load are supplied by the authoritative runner.
#include "ns3/core-module.h"
#include "ns3/internet-module.h"
#include "ns3/network-module.h"
#include "ns3/point-to-point-module.h"
#include "ns3/traffic-control-module.h"
#include <cmath>
#include <iomanip>
#include <iostream>
#include <set>
#include <sstream>
#include <vector>
using namespace ns3;

class ProbeHeader : public Header {
  public:
    uint32_t pair = 0, seq = 0;
    uint64_t tx = 0;
    uint8_t window = 0;
    static TypeId GetTypeId() {
        static TypeId t =
            TypeId("SelfHealingProbeHeader").SetParent<Header>().AddConstructor<ProbeHeader>();
        return t;
    }
    TypeId GetInstanceTypeId() const override { return GetTypeId(); }
    uint32_t GetSerializedSize() const override { return 17; }
    void Serialize(Buffer::Iterator i) const override {
        i.WriteHtonU32(pair);
        i.WriteHtonU32(seq);
        i.WriteHtonU64(tx);
        i.WriteU8(window);
    }
    uint32_t Deserialize(Buffer::Iterator i) override {
        pair = i.ReadNtohU32();
        seq = i.ReadNtohU32();
        tx = i.ReadNtohU64();
        window = i.ReadU8();
        return 17;
    }
    void Print(std::ostream &o) const override { o << pair << ':' << seq; }
};
struct PairStats {
    uint64_t tx = 0, rx = 0, delay = 0;
    uint32_t u = 0, v = 0;
};
struct LinkStats {
    uint32_t u, v;
    uint64_t bytes = 0, packets = 0, drops = 0;
    std::set<uint32_t> pairs;
};
struct Flow {
    Ptr<Socket> socket;
    Ptr<RandomVariableStream> arrivals;
    uint32_t pair, seq = 0;
    double rate;
    bool poisson;
};
static std::vector<PairStats> pairs;
static std::vector<LinkStats> links;
static bool InWindow() {
    return Simulator::Now() >= Seconds(0.5) && Simulator::Now() < Seconds(2.5);
}
static void Receive(Ptr<Socket> socket) {
    while (auto p = socket->Recv()) {
        NS_ABORT_MSG_IF(p->GetSize() != 1000, "Unexpected UDP payload size");
        ProbeHeader h;
        p->RemoveHeader(h);
        NS_ABORT_MSG_IF(h.pair >= pairs.size(), "Invalid pair ID");
        if (h.window) {
            auto &s = pairs[h.pair];
            ++s.rx;
            s.delay += Simulator::Now().GetNanoSeconds() - h.tx;
        }
    }
}
static void Send(Flow *f) {
    if (Simulator::Now() >= Seconds(2.5))
        return;
    ProbeHeader h;
    h.pair = f->pair;
    h.seq = f->seq++;
    h.tx = Simulator::Now().GetNanoSeconds();
    h.window = InWindow();
    if (h.window)
        ++pairs[f->pair].tx;
    auto packet = Create<Packet>(1000 - h.GetSerializedSize());
    packet->AddHeader(h);
    // Count attempts even when the disconnected graph has no route.
    f->socket->Send(packet);
    double interval = f->poisson ? f->arrivals->GetValue() : 1.0 / f->rate;
    Simulator::Schedule(Seconds(interval), &Send, f);
}
static void WireTx(uint32_t index, Ptr<const Packet> packet) {
    NS_ABORT_MSG_IF(packet->GetSize() != 1030, "Expected exactly 1030 PPP wire bytes");
    auto p = packet->Copy();
    PppHeader ppp;
    Ipv4Header ip;
    UdpHeader udp;
    p->RemoveHeader(ppp);
    p->RemoveHeader(ip);
    p->RemoveHeader(udp);
    ProbeHeader h;
    p->RemoveHeader(h);
    links[index].pairs.insert(h.pair);
    if (InWindow()) {
        links[index].bytes += packet->GetSize();
        ++links[index].packets;
    }
}
static void Drop(uint32_t index, Ptr<const Packet>) {
    if (InWindow())
        ++links[index].drops;
}
int main(int argc, char **argv) {
    uint32_t n = 14, seed = 1;
    double rate = 1.5;
    std::string edges, mode = "probe";
    CommandLine cmd(__FILE__);
    cmd.AddValue("n", "Node count", n);
    cmd.AddValue("seed", "Independent seed", seed);
    cmd.AddValue("edges", "Semicolon separated u,v edges", edges);
    cmd.AddValue("mode", "probe or Poisson regime", mode);
    cmd.AddValue("rate", "Packets/second/direction", rate);
    cmd.Parse(argc, argv);
    RngSeedManager::SetSeed(seed);
    RngSeedManager::SetRun(1);
    Config::SetDefault("ns3::Ipv4GlobalRouting::RandomEcmpRouting", BooleanValue(false));
    NodeContainer nodes;
    nodes.Create(n);
    InternetStackHelper internet;
    internet.Install(nodes);
    PointToPointHelper p2p;
    // Let every packet reach DropTail, including arrivals when it is full.
    p2p.DisableFlowControl();
    p2p.SetDeviceAttribute("DataRate", StringValue("10Mbps"));
    p2p.SetChannelAttribute("Delay", StringValue("50ms"));
    p2p.SetQueue("ns3::DropTailQueue<Packet>", "MaxSize", StringValue("50p"));
    std::vector<Ipv4Address> addresses(n, Ipv4Address::GetAny());
    Ipv4AddressHelper address;
    address.SetBase("10.0.0.0", "255.255.255.252");
    std::stringstream input(edges);
    std::string edge;
    while (std::getline(input, edge, ';')) {
        auto comma = edge.find(',');
        uint32_t u = std::stoul(edge.substr(0, comma)), v = std::stoul(edge.substr(comma + 1));
        auto devices = p2p.Install(nodes.Get(u), nodes.Get(v));
        auto interfaces = address.Assign(devices);
        address.NewNetwork();
        // With flow control disabled, address assignment installs no queue disc.
        for (uint32_t d = 0; d < 2; ++d) {
            NS_ABORT_MSG_IF(
                nodes.Get(d ? v : u)->GetObject<TrafficControlLayer>()->GetRootQueueDiscOnDevice(
                    devices.Get(d)),
                "Unexpected queue disc");
        }
        for (uint32_t d = 0; d < 2; ++d) {
            uint32_t a = d ? v : u, b = d ? u : v;
            if (addresses[a] == Ipv4Address::GetAny())
                addresses[a] = interfaces.GetAddress(d);
            uint32_t idx = links.size();
            links.push_back({a, b, 0, 0, 0, {}});
            devices.Get(d)->TraceConnectWithoutContext("PhyTxBegin",
                                                       MakeBoundCallback(&WireTx, idx));
            DynamicCast<PointToPointNetDevice>(devices.Get(d))
                ->GetQueue()
                ->TraceConnectWithoutContext("Drop", MakeBoundCallback(&Drop, idx));
        }
    }
    Ipv4GlobalRoutingHelper::PopulateRoutingTables();
    std::vector<Ptr<Socket>> sinks;
    for (uint32_t u = 0; u < n; ++u) {
        auto s = Socket::CreateSocket(nodes.Get(u), UdpSocketFactory::GetTypeId());
        NS_ABORT_MSG_IF(s->Bind(InetSocketAddress(Ipv4Address::GetAny(), 9000)) < 0,
                        "Sink bind failed");
        s->SetRecvCallback(MakeCallback(&Receive));
        sinks.push_back(s);
    }
    pairs.resize(n * (n - 1) / 2);
    std::vector<Flow> flows(n * (n - 1));
    auto phase = CreateObject<UniformRandomVariable>();
    phase->SetStream(1);
    uint32_t id = 0, fi = 0;
    for (uint32_t u = 0; u < n; ++u)
        for (uint32_t v = u + 1; v < n; ++v, ++id) {
            pairs[id].u = u;
            pairs[id].v = v;
            for (uint32_t d = 0; d < 2; ++d, ++fi) {
                auto &f = flows[fi];
                f.pair = id;
                f.rate = rate;
                f.poisson = mode != "probe";
                f.socket =
                    Socket::CreateSocket(nodes.Get(d ? v : u), UdpSocketFactory::GetTypeId());
                f.socket->Bind();
                f.socket->Connect(InetSocketAddress(addresses[d ? u : v], 9000));
                auto exp = CreateObject<ExponentialRandomVariable>();
                exp->SetAttribute("Mean", DoubleValue(1.0 / rate));
                exp->SetStream(100 + fi);
                f.arrivals = exp;
                double first = f.poisson ? exp->GetValue() : phase->GetValue(0, 1.0 / rate);
                Simulator::Schedule(Seconds(first), &Send, &f);
            }
        }
    Simulator::Stop(Seconds(3.5));
    Simulator::Run();
    std::cout << std::setprecision(17) << "{\"pairs\":[";
    double total = 0;
    for (uint32_t k = 0; k < pairs.size(); ++k) {
        const auto &s = pairs[k];
        double pdr = s.tx ? double(s.rx) / s.tx : 0,
               delay = s.rx ? double(s.delay) / s.rx / 1e6 : 0;
        double score = s.rx ? pdr / (1 + std::exp(delay / 50.0 - 4.0)) : 0;
        total += score;
        if (k)
            std::cout << ',';
        std::cout << "{\"pairId\":" << k << ",\"u\":" << s.u << ",\"v\":" << s.v
                  << ",\"txCount\":" << s.tx << ",\"rxCount\":" << s.rx
                  << ",\"delaySumNs\":" << s.delay << ",\"pdr\":" << pdr
                  << ",\"avgDelayMs\":" << delay << ",\"h_eff\":" << delay / 50
                  << ",\"score\":" << score << '}';
    }
    std::cout << "],\"S_ns3\":" << total / pairs.size() << ",\"directed_links\":[";
    for (uint32_t i = 0; i < links.size(); ++i) {
        auto &s = links[i];
        if (i)
            std::cout << ',';
        std::cout << "{\"u\":" << s.u << ",\"v\":" << s.v << ",\"wire_bytes\":" << s.bytes
                  << ",\"packets\":" << s.packets
                  << ",\"utilization\":" << s.bytes * 8.0 / (2 * 1e7)
                  << ",\"queue_drops\":" << s.drops << ",\"routed_pair_count\":" << s.pairs.size()
                  << ",\"routed_pair_ids\":[";
        bool first = true;
        for (auto k : s.pairs) {
            if (!first)
                std::cout << ',';
            first = false;
            std::cout << k;
        }
        std::cout << "]}";
    }
    std::cout << "]}" << std::endl;
    Simulator::Destroy();
}
