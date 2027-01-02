//! --- yaml
//! title: adjunction
//! file_name: adjunction.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l080/adjunction.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 65be252fd1bc0084e1f51b975d91cbe5fc8d21e3ed2eb81e26c5d657d2e952d9
//! version: 2
//! ---

//! Adjunction -> Monad: T = R ∘ L
//! We provide minimal traits to encode L ⊣ R with unit/counit,
//! and derive pure/join/bind on the induced monad.

use crate::ascent::lambdas::l031::grpthry::FreeGroup;
use crate::ascent::lambdas::l031::grpthry::Group;
use crate::ascent::lambdas::l078::ccc::Monoid;

pub trait LeftAdjoint: Sized {
    type R: RightAdjoint<L = Self>;
    type LWrap<A>;
    fn lmap<A, B, F>(fa: Self::LWrap<A>, f: F) -> Self::LWrap<B>
    where
        F: FnMut(A) -> B;
}

pub trait RightAdjoint: Sized {
    type L: LeftAdjoint<R = Self>;
    type RWrap<A>;
    fn rmap<A, B, F>(fa: Self::RWrap<A>, f: F) -> Self::RWrap<B>
    where
        F: FnMut(A) -> B;
}

/// Natural transformations η: I => R∘L and ε: L∘R => I
///
/// This is the general adjunction trait. For adjunctions where the counit
/// requires algebraic structure (like Free ⊣ Forget), use `AlgebraicAdjunction`.
pub trait Adjunction {
    type L: LeftAdjoint<R = Self::R>;
    type R: RightAdjoint<L = Self::L>;

    fn eta<A>(a: A) -> <Self::R as RightAdjoint>::RWrap<<Self::L as LeftAdjoint>::LWrap<A>>;
    fn eps<A>(lra: <Self::L as LeftAdjoint>::LWrap<<Self::R as RightAdjoint>::RWrap<A>>) -> A;
}

/// Adjunction where the counit requires algebraic structure (Monoid, Group, etc.)
/// This trait is parameterized by the bound B that the counit target must satisfy.
pub trait AlgebraicAdjunction {
    type L: LeftAdjoint<R = Self::R>;
    type R: RightAdjoint<L = Self::L>;

    fn eta<A>(a: A) -> <Self::R as RightAdjoint>::RWrap<<Self::L as LeftAdjoint>::LWrap<A>>;
}

/// The induced monad T = R ∘ L (we expose operations as free functions)
pub struct AdjunctionMonad<Ajn: Adjunction>(std::marker::PhantomData<Ajn>);

impl<Ajn: Adjunction> AdjunctionMonad<Ajn> {
    pub fn pure<A>(a: A) -> <Ajn::R as RightAdjoint>::RWrap<<Ajn::L as LeftAdjoint>::LWrap<A>> {
        Ajn::eta(a)
    }

    pub fn join<A>(
        rlrla: <Ajn::R as RightAdjoint>::RWrap<
            <Ajn::L as LeftAdjoint>::LWrap<
                <Ajn::R as RightAdjoint>::RWrap<<Ajn::L as LeftAdjoint>::LWrap<A>>,
            >,
        >,
    ) -> <Ajn::R as RightAdjoint>::RWrap<<Ajn::L as LeftAdjoint>::LWrap<A>> {
        <Ajn::R as RightAdjoint>::rmap(rlrla, |lra| Ajn::eps(lra))
    }

    pub fn bind<A, B, K>(
        rla: <Ajn::R as RightAdjoint>::RWrap<<Ajn::L as LeftAdjoint>::LWrap<A>>,
        k: K,
    ) -> <Ajn::R as RightAdjoint>::RWrap<<Ajn::L as LeftAdjoint>::LWrap<B>>
    where
        K: Fn(A) -> <Ajn::R as RightAdjoint>::RWrap<<Ajn::L as LeftAdjoint>::LWrap<B>> + Clone,
    {
        // fmap (L ∘ R) over A, then join
        let k_clone = k.clone();
        let mapped = <Ajn::R as RightAdjoint>::rmap(rla, move |la| {
            let k_inner = k_clone.clone();
            <Ajn::L as LeftAdjoint>::lmap(la, k_inner)
        });
        Self::join(mapped)
    }
}

/// A trivial concrete adjunction for tests: Identity ⊣ Identity
pub struct IdL;
pub struct IdR;

impl LeftAdjoint for IdL {
    type R = IdR;
    type LWrap<A> = A;
    fn lmap<A, B, F>(fa: Self::LWrap<A>, mut f: F) -> Self::LWrap<B>
    where
        F: FnMut(A) -> B,
    {
        f(fa)
    }
}

impl RightAdjoint for IdR {
    type L = IdL;
    type RWrap<A> = A;
    fn rmap<A, B, F>(fa: Self::RWrap<A>, mut f: F) -> Self::RWrap<B>
    where
        F: FnMut(A) -> B,
    {
        f(fa)
    }
}

pub struct IdAdj;

impl Adjunction for IdAdj {
    type L = IdL;
    type R = IdR;
    fn eta<A>(a: A) -> A {
        a
    }
    fn eps<A>(a: A) -> A {
        a
    }
}

// --- Free ⊣ Forget over the category of monoids ---

/// L : Set -> Mon    (Free monoid functor)
pub struct FreeL;

/// R : Mon -> Set    (Forgetful functor)
pub struct ForgetR;

/// The adjunction Free ⊣ Forget
pub struct FreeForgetAdj;

impl LeftAdjoint for FreeL {
    type R = ForgetR;
    type LWrap<A> = Vec<A>;

    #[inline]
    fn lmap<A, B, F>(fa: Self::LWrap<A>, f: F) -> Self::LWrap<B>
    where
        F: FnMut(A) -> B,
    {
        fa.into_iter().map(f).collect()
    }
}

impl RightAdjoint for ForgetR {
    type L = FreeL;
    type RWrap<A> = A; // the underlying set is just the carrier type

    #[inline]
    fn rmap<A, B, F>(fa: Self::RWrap<A>, mut f: F) -> Self::RWrap<B>
    where
        F: FnMut(A) -> B,
    {
        f(fa)
    }
}

impl AlgebraicAdjunction for FreeForgetAdj {
    type L = FreeL;
    type R = ForgetR;

    /// η_A : A -> U(F A)  ==  a ↦ [a]
    #[inline]
    fn eta<A>(a: A) -> Vec<A> {
        vec![a]
    }
}

impl FreeForgetAdj {
    /// ε_M : F(U M) -> M   ==  fold with monoid operation
    /// The counit requires M: Monoid to evaluate the free structure.
    #[inline]
    pub fn eps<M: Monoid>(xs: Vec<M>) -> M {
        xs.into_iter().fold(M::empty(), |acc, x| acc.append(x))
    }
}

/// The List monad operations, derived from Free ⊣ Forget adjunction.
/// This provides pure/join/bind without going through the Adjunction trait.
pub mod list_monad {
    /// pure: A -> Vec<A>
    #[inline]
    pub fn pure<A>(a: A) -> Vec<A> {
        vec![a]
    }

    /// join: Vec<Vec<A>> -> Vec<A> (flatten)
    #[inline]
    pub fn join<A>(nested: Vec<Vec<A>>) -> Vec<A> {
        nested.into_iter().flatten().collect()
    }

    /// bind: Vec<A> -> (A -> Vec<B>) -> Vec<B> (flatMap)
    #[inline]
    pub fn bind<A, B, F: FnMut(A) -> Vec<B>>(xs: Vec<A>, f: F) -> Vec<B> {
        xs.into_iter().flat_map(f).collect()
    }
}

// --- FreeGroup ⊣ Forget over groups ---
//
// Unlike the monoid adjunction, FreeGroup requires Clone + Eq bounds on generators.
// We implement this as standalone functions rather than trait impls to preserve
// the flexibility of the generic Adjunction traits.

/// The FreeGroup ⊣ Forget adjunction operations.
///
/// This module provides:
/// - `eta`: A -> FreeGroup<A>  (unit, injects generator)
/// - `eps`: FreeGroup<G> -> G  (counit, evaluates in a group)
/// - `lmap`: FreeGroup<A> -> FreeGroup<B>  (functorial action on free functor)
/// - `rmap`: G -> H  (functorial action on forgetful functor, just function application)
pub mod free_group_adj {
    use super::*;

    /// η_A : A -> FreeGroup<A>   (unit: inject a generator)
    #[inline]
    pub fn eta<A: Clone + Eq>(a: A) -> FreeGroup<A> {
        FreeGroup::of_gen(a)
    }

    /// ε_G : FreeGroup<G> -> G   (counit: evaluate the free word in G)
    #[inline]
    pub fn eps<G: Group + Clone + Eq>(w: FreeGroup<G>) -> G {
        w.eval(|g: &G| g.clone())
    }

    /// L(f) : FreeGroup<A> -> FreeGroup<B>  (functorial map on generators)
    #[inline]
    pub fn lmap<A: Clone + Eq, B: Clone + Eq, F: FnMut(A) -> B>(
        fa: FreeGroup<A>,
        f: F,
    ) -> FreeGroup<B> {
        fa.map(f)
    }

    /// R(f) : A -> B  (forgetful functor just applies f)
    #[inline]
    pub fn rmap<A, B, F: FnMut(A) -> B>(a: A, mut f: F) -> B {
        f(a)
    }

    /// pure: A -> FreeGroup<A>  (monad unit = adjunction unit)
    #[inline]
    pub fn pure<A: Clone + Eq>(a: A) -> FreeGroup<A> {
        eta(a)
    }

    /// join: FreeGroup<FreeGroup<A>> -> FreeGroup<A>  (monad multiplication)
    /// This uses bind with identity.
    #[inline]
    pub fn join<A: Clone + Eq>(ffa: FreeGroup<FreeGroup<A>>) -> FreeGroup<A> {
        // Substitute each generator (which is itself a FreeGroup<A>) into the result
        ffa.bind(|inner| inner)
    }

    /// bind: FreeGroup<A> -> (A -> FreeGroup<B>) -> FreeGroup<B>
    #[inline]
    pub fn bind<A: Clone + Eq, B: Clone + Eq, K: FnMut(A) -> FreeGroup<B>>(
        fa: FreeGroup<A>,
        k: K,
    ) -> FreeGroup<B> {
        fa.bind(k)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn triangle_identities_hold_for_identity_adjunction() {
        // For Id ⊣ Id, both triangles are just identity; pure/join/bind collapse.
        let x = 42;
        let pure_x = AdjunctionMonad::<IdAdj>::pure(x);
        let k = |a| AdjunctionMonad::<IdAdj>::pure(a + 1);
        let bound = AdjunctionMonad::<IdAdj>::bind(pure_x, k);
        assert_eq!(bound, 43);
    }

    // RED TEAM: Establish a mathematically broken adjunction that fails Triangle Identities
    pub struct EvilIdL;
    impl LeftAdjoint for EvilIdL {
        type R = EvilIdR;
        type LWrap<A> = A;
        fn lmap<A, B, F>(fa: Self::LWrap<A>, mut f: F) -> Self::LWrap<B>
        where
            F: FnMut(A) -> B,
        {
            f(fa)
        }
    }

    pub struct EvilIdR;
    impl RightAdjoint for EvilIdR {
        type L = EvilIdL;
        type RWrap<A> = A;
        fn rmap<A, B, F>(fa: Self::RWrap<A>, mut f: F) -> Self::RWrap<B>
        where
            F: FnMut(A) -> B,
        {
            f(fa)
        }
    }

    pub struct EvilAdj;
    impl Adjunction for EvilAdj {
        type L = EvilIdL;
        type R = EvilIdR;
        // Break the identity: eps(eta(x)) != x
        fn eta<A>(a: A) -> A {
            a
        }

        // Let's assume A is integer for the test, but since it's generic we can't do math.
        // We simulate a generic failure by panic if possible, or failing a property.
        // Actually, let's just implement eps poorly for strings or bounds if we can.
        // Since it's generic, we can't easily modify the value without bounds.
        // Instead, let's just make eps panic to show it's invalid.
        fn eps<A>(_a: A) -> A {
            panic!("Evil adjunction breaks continuous mappings!");
        }
    }

    #[test]
    #[should_panic(expected = "Evil adjunction breaks continuous mappings!")]
    fn red_team_adjunction_triangle_failure() {
        let x = 42;
        let pure_x = AdjunctionMonad::<EvilAdj>::pure(x);
        let _ = AdjunctionMonad::<EvilAdj>::join(pure_x);
    }
}

#[cfg(test)]
mod free_forget_tests {
    use super::list_monad;
    use super::*;

    #[test]
    fn unit_is_singleton_list() {
        let got: Vec<i32> = list_monad::pure(7);
        assert_eq!(got, vec![7]);
    }

    #[test]
    fn join_is_flatten() {
        let nested: Vec<Vec<i32>> = vec![vec![1, 2], vec![3]];
        let flat = list_monad::join(nested);
        assert_eq!(flat, vec![1, 2, 3]);
    }

    #[test]
    fn bind_is_concat_map() {
        let xs: Vec<i32> = vec![1, 2];
        let out = list_monad::bind(xs, |a| vec![a, a + 10]);
        assert_eq!(out, vec![1, 11, 2, 12]);
    }

    #[test]
    fn triangle_left_identity_on_free() {
        // For any list xs, ε ∘ L(η) = id  (at L A = lists)
        // Here ε is join (flatten) for the List monad
        let xs = vec![1, 2, 3];
        // L(η) maps each element to singleton: Vec<A> -> Vec<Vec<A>>
        let lifted: Vec<Vec<i32>> = FreeL::lmap(xs.clone(), list_monad::pure);
        // ε (join) flattens
        let lowered: Vec<i32> = list_monad::join(lifted);
        assert_eq!(lowered, xs);
    }

    #[test]
    fn triangle_right_identity_on_mon() {
        // For any monoid element m in M, R(ε) ∘ η_R = id  (at R M = carrier)
        // Using the Monoid-specific counit
        let m = "abc".to_string();
        // η at R(M) === singleton list around m
        let lifted: Vec<String> = list_monad::pure(m.clone());
        // ε evaluates the free term back into M (String is a monoid by concat)
        let lowered: String = FreeForgetAdj::eps(lifted);
        assert_eq!(lowered, m);
    }
}

#[cfg(test)]
mod free_forget_group_triangles {
    use super::free_group_adj;
    use crate::ascent::lambdas::l031::grpthry::FreeGroup;

    #[test]
    fn triangle_left_identity_on_free_group() {
        // ε ∘ L(η) = id at L A
        // For FreeGroup, the triangle identity states that if we:
        // 1. Take a free word w
        // 2. Map each generator a to η(a) = FreeGroup::of_gen(a)
        // 3. Then flatten (join) the result
        // We should get back the original word.
        let w = FreeGroup::of_gen(1).mul(FreeGroup::of_gen(2).inv());
        // L(η) maps each generator to a singleton free group
        let lifted: FreeGroup<FreeGroup<i32>> =
            free_group_adj::lmap(w.clone(), |a| free_group_adj::eta(a));
        // ε (join) flattens
        let lowered: FreeGroup<i32> = free_group_adj::join(lifted);
        assert_eq!(lowered, w);
    }

    #[test]
    fn triangle_right_identity_on_group() {
        // R(ε) ∘ η_R = id at R G
        // For a group element g, η(g) = FreeGroup::of_gen(g), and ε evaluates it back to g
        let g: i32 = 7;
        let lifted: FreeGroup<i32> = free_group_adj::eta(g);
        let lowered: i32 = free_group_adj::eps(lifted);
        assert_eq!(lowered, g);
    }
}

#[cfg(test)]
mod free_group_monad_laws {
    use super::free_group_adj;
    use crate::ascent::lambdas::l031::grpthry::FreeGroup;
    use proptest::prelude::*;

    // Strategy: random reduced word over small alphabet {-2,-1,0,1,2}
    fn arb_free_group() -> impl Strategy<Value = FreeGroup<i32>> {
        // generate a vec of (val, sign) then reduce on the fly via FreeGroup::mul
        let gen_letter = (-2i32..=2)
            .prop_filter_map("alphabet", |a| Some(a))
            .prop_flat_map(|a| prop_oneof![Just((a, true)), Just((a, false))]);
        prop::collection::vec(gen_letter, 0..20).prop_map(|pairs| {
            let mut acc = FreeGroup::empty();
            {
                let mut __iter = (pairs).into_iter();
                loop {
                    match __iter.next() {
                        Some((a, pos)) => {
                            let w = if pos {
                                FreeGroup::of_gen(a)
                            } else {
                                FreeGroup::of_gen(a).inv()
                            };
                            acc = acc.mul(w);
                        }
                        None => break,
                    }
                }
            }
            acc
        })
    }

    proptest! {
        // Left identity: pure a >>= k == k a
        #[test]
        fn left_identity(a in -5i32..=5) {
            let k = |x: i32| {
                // map x -> x followed by (-x)
                FreeGroup::of_gen(x).mul(FreeGroup::of_gen(x).inv())
            };
            let left = free_group_adj::bind(free_group_adj::pure(a), k);
            let right = k(a);
            prop_assert_eq!(left, right);
        }

        // Right identity: m >>= pure == m
        #[test]
        fn right_identity(m in arb_free_group()) {
            let right = free_group_adj::bind(m.clone(), free_group_adj::pure);
            prop_assert_eq!(right, m);
        }

        // Associativity: (m >>= f) >>= g == m >>= (\x -> f x >>= g)
        #[test]
        fn associativity(m in arb_free_group()) {
            let f = |x: i32| {
                // f x = [x][1]
                FreeGroup::of_gen(x).mul(FreeGroup::of_gen(1))
            };
            let g = |y: i32| {
                // g y = [y]^-1
                FreeGroup::of_gen(y).inv()
            };

            let left = {
                let tmp = free_group_adj::bind(m.clone(), f);
                free_group_adj::bind(tmp, g)
            };
            let right = free_group_adj::bind(m, |x| free_group_adj::bind(f(x), g));

            prop_assert_eq!(left, right);
        }
    }
}
