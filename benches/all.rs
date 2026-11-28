use kopis::kem_traits::{Decapsulate, Decapsulator, KeyInit};
use kopis::{kopis512, kopis768, kopis1024};

use criterion::{Criterion, criterion_group, criterion_main};

// We use `iter_with_large_drop` so that we do not count zeroization time

macro_rules! bench_kopis_variant {
    ($bench_name:ident, $privkey_name:ty) => {
        fn $bench_name(c: &mut Criterion) {
            let seed = [0u8; 32];
            let sk = <$privkey_name>::new(&seed.into());
            let pk = sk.encapsulation_key().clone();
            let (ct, _) = pk.encapsulate_deterministic(&seed);

            let input = (seed, sk, pk, ct);
            let mut group = c.benchmark_group(stringify!($bench_name));

            group.bench_with_input("gen-keypair-derand", &input, |b, (seed, ..)| {
                b.iter_with_large_drop(|| <$privkey_name>::new(&(*seed).into()))
            });

            group.bench_with_input("encap-derand", &input, |b, (seed, _, pk, _)| {
                b.iter_with_large_drop(|| pk.encapsulate_deterministic(seed))
            });

            group.bench_with_input("decap", &input, |b, (_, sk, _, ct)| {
                b.iter_with_large_drop(|| sk.decapsulate(ct))
            });

            group.finish();
        }
    };
}

bench_kopis_variant!(kopis512, kopis512::DecapsulationKey);
bench_kopis_variant!(kopis768, kopis768::DecapsulationKey);
bench_kopis_variant!(kopis1024, kopis1024::DecapsulationKey);

criterion_group!(kopis_benches, kopis512, kopis768, kopis1024);
criterion_main!(kopis_benches);
