use _v0::symbol_wire::*;

#[test]
fn end_to_end_fake_provider_packet() {
    let packet = Packet::parse("carrier<lp>\ntry<x=2,y=2>\nhit<10>\nqed<try=opt>\n>QED>\n").unwrap();
    let layered = Layered::new(packet).deepen(Packet::default()).unwrap();
    let shell = wrap_shell("hello world", layered);
    assert_eq!(shell.inner.layer, 2);
    let demand = [("opt".to_string(), "10".to_string())].into_iter().collect();
    let fake = FakeProvider { response: "opt=10\n".into() };
    assert!(fake.run(&demand, &AntibodyRegistry::seeded()).is_ok());
    assert_eq!(_v0::authority_effect(), None);
}
