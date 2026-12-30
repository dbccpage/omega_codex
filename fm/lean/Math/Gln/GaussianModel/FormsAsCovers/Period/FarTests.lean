import Gln.GaussianModel.FormsAsCovers.Period.TotalSpace
import Gln.GaussianModel.FormsAsCovers.Period.FibreIndependence

namespace FormsAsCovers.Period

open GaussianFoundations FormsAsCovers.Tests Filter Space Tests.Sheaves
open GaussianFoundations.Ideles (Place)

variable {F P P' ι Λ κ L : Type} [Field F] [NumberField F] {Z : Flow} {B : Boxes F Z ι} {Y : Space P} {Y' : Space P'} {i : P' → P}
  {𝒯 : AddSubmonoid (Z → ℝ)} {ψ : Z → ℝ} {S : Finset (Place F)} {A : Set ι} {r : ℝ} [PseudoMetricSpace Λ] {k : ℕ} {𝒜 : Atlas Y' k Λ κ L}

instance : CountableInterFilter (Y.rich ×ˢ Y'.rich) := inferInstanceAs (CountableInterFilter (comap _ _ ⊓ comap _ _))

theorem admits_of_le {U V c 𝒮} (h : 𝒜.Admits 𝒮 U c) (d : V ∈ Y'.Div) (p : 0 ≤ V) (l : V ≤ U) : 𝒜.Admits 𝒮 V c :=
  ⟨d, p, h.pos, fun j q a b c => (l q).trans (h.le j q a b c)⟩

namespace Base

variable (D : Base B Y 𝒯) (N : 𝒜.Net)

variable (i) in
structure Localises (T : Tests.Sheaves P) (T' : Tests.Sheaves P') (ρ : T.Ob → T'.Ob) (χ : T'.Ob → ℝ) (χ₀ : T.Ob → ℝ) : Prop where
  restricts (𝔭) : Restricts i T T' (D.special 𝔭) ρ
  kills (𝔭) {U M} : T.LiesOn (D.special 𝔭) M → T.Kills U M → T'.Kills (U ∘ i) (ρ M)
  cone (𝔭) {U M} : T.Eff U → T.LiesOn (D.special 𝔭) M → ρ (T.cone U M) = T'.cone (U ∘ i) (ρ M)
  mass (𝔭) : ∃ c ≥ 0, ∀ M, T.LiesOn (D.special 𝔭) M → T'.mass (ρ M) ≤ c * T.mass M
  isTest : ∃ a, T'.IsTest (fun _ => True) a χ
  total : ∃ a, T.IsTest (fun _ => True) a χ₀
  euler {𝔭 M} : T.LiesOn (D.special 𝔭) M → χ (ρ M) = χ₀ M

variable {D} in
theorem Localises.comp {T T' ρ χ χ₀ 𝔭 a t} (h : D.Localises i T T' ρ χ χ₀) (k : T'.IsTest (T'.LiesOn (D.special 𝔭 ∘ i)) a t) :
    ∃ b, T.IsTest (T.LiesOn (D.special 𝔭)) b (t ∘ ρ) :=
  let ⟨c, p, l⟩ := h.mass 𝔭
  ⟨a * c, (h.restricts 𝔭).additive k.1, mul_nonneg k.2 p, fun m => (k.le ((h.restricts 𝔭).liesOn m m)).trans (by have := k.2; grw [l _ m, mul_assoc])⟩

variable (i) in
structure HasTest (𝔭 : Place F) (f : L → ℝ) : Prop where
  admits : ∃ c, 𝒜.Admits f.support (D.special 𝔭 ∘ i) c
  concave : Y'.ConvexOn {p | 0 < D.special 𝔭 (i p)} (-(D.special 𝔭 ∘ i))
  rapid : N.Rapid f.support f

variable (i S 𝒜) in
def IsOwn (ψ : Z → ℝ) (f : L → ℝ) : Prop :=
  ∃ U c, 𝒜.Admits f.support U c ∧ ∀ J, B.prime J ∉ S → ∀ p, 0 < D.fibre J (i p) → D.band ψ (i p) ≤ U p

theorem restricts (h : IsDenseProfileMonoid 𝒯) (J) (m : ψ ∈ 𝒯) : ∀ᶠ T in Y.rich, (∀ ⦃M⦄, T.LiesOn (D.band ψ) M → T.LiesOn (D.special (B.prime J)) (T.cone (D.fibre J) M)) ∧
    ∀ ⦃T' ρ χ χ₀ U⦄, D.Localises i T T' ρ χ χ₀ → U ≤ D.band ψ → Restricts i T T' U fun M => ρ (T.cone (D.fibre J) M) := by
  filter_upwards [eventually_div (D.fibre_div J), eventually_inf (D.fibre_div J) (D.band_mem_div m)] with T d inf
  have e : T.Eff _ := ⟨d, D.fibre_nonneg J⟩
  have on {M} (o : T.LiesOn (D.band ψ) M) := (inf _ (liesOn_cone e M) ((thick_liesOn _).cone e o)).of_isBelow (D.meet h J m)
  refine ⟨@on, fun T' ρ χ χ₀ U h l => ?_⟩
  replace on {M} (o : T.LiesOn U M) := on (o.mono fun p _ => l p)
  have k := h.restricts (B.prime J)
  exact ⟨k.div, fun t a b => k.ext (T.cone_ext e t) (on a) (on b), fun a b => k.liesOn (on a) ((thick_liesOn _).cone e b),
    fun d a => by rw [T.cone_twist e d, k.twist d (on a)]⟩

variable (lift : ∀ u ∈ Y'.Div, ∃ v ∈ Y.Div, v ∘ i = u) (comp : ∀ u ∈ Y.Div, u ∘ i ∈ Y'.Div) (h : IsDenseProfileMonoid 𝒯) {H : P' → ℝ} {n : ℕ} (bdd : N.Bounded H n)
  {f g : L → ℝ} {𝔭 : Place F}

include bdd in
theorem isTest_special (x : D.HasTest i N 𝔭 f) : ∀ᶠ T' in Y'.rich, ∀ ⦃T ρ χ χ₀⦄, D.Localises i T T' ρ χ χ₀ →
    ∃ a, T'.IsTest (T'.LiesOn (D.special 𝔭 ∘ i)) a (N.test T' f (D.special 𝔭 ∘ i) χ) :=
  (N.isTest bdd x.admits.choose_spec x.concave x.rapid).mono fun _ ⟨_, t⟩ _ _ _ _ l => ⟨_, (t _ _ (l.isTest.choose_spec.mono fun _ _ => trivial)).2⟩

variable (i) in
structure IsFibreTest (f : L → ℝ) (ψ : Z → ℝ) (U : P → ℝ) (T : Tests.Sheaves P) (χ₀ : T.Ob → ℝ) (d : ℝ) (τ : T.Ob → ℝ) : Prop where
  additive : T.Additive (T.LiesOn (D.band ψ)) τ
  avoids {M} : T.LiesOn (D.band ψ ⊓ (D.band ψ - U)) M → τ M = 0
  out : ∃ T' ρ χ, Restricts i T T' (D.band ψ ⊓ U) ρ ∧ HasFarTests N f T' ((D.band ψ ⊓ U) ∘ i) χ ∧ ∀ M, T.LiesOn (D.band ψ ⊓ U) M →
    χ (ρ M) = d * (χ₀ M - χ₀ (T.twist (-D.fast) M)) ∧ τ M = N.test T' f ((D.band ψ ⊓ U) ∘ i) χ (ρ M)

include lift comp in
theorem fibre_eq {U} (m : ψ ∈ 𝒯) (u : U ∈ Y.Div) : ∀ᶠ T in Y.rich, ∀ ⦃χ₀ d τ τ' M⦄, D.IsFibreTest i N f ψ U T χ₀ d τ →
    D.IsFibreTest i N f ψ U T χ₀ 1 τ' → T.LiesOn (D.band ψ) M → τ M = d * τ' M := by
  have b := D.band_mem_div m
  filter_upwards [test_fibres lift N f (inf_div b u) (comp _ (inf_div b u)),
    eventually_cover (cond · U (D.band ψ - U)) b (Bool.forall_bool.2 ⟨sub_mem b u, u⟩) 2 fun p _ => by
      by_contra! n; linarith [show 2 * U p < _ from n true, show 2 * (D.band ψ p - U p) < _ from n false]] with T fib cov χ₀ d τ τ' M x y o
  refine sub_eq_zero.1 (cov _ (x.1.sub (y.1.smul d)) (fun z M o => sub_eq_zero.2 ?_) M o)
  cases z
  · simp [x.avoids o, y.avoids o]
  obtain ⟨⟨_, _, _, r, t, e⟩, _, _, _, r', t', e'⟩ := And.intro x.out y.out
  rw [(e M o).2, fib (c := d) r r' t t' (fun M o => by rw [(e M o).1, (e' M o).1, one_mul]) M o, ← (e' M o).2]; rfl

include comp h bdd

theorem isFibreTest_cone {J U c} (x : D.HasTest i N (B.prime J) f) (m : ψ ∈ 𝒯) (u : U ∈ Y.Div) (adm : 𝒜.Admits f.support (U ∘ i) c)
    (le : ∀ p, 0 < D.fibre J (i p) → D.band ψ (i p) ≤ U (i p)) : ∀ᶠ T in Y.rich ×ˢ Y'.rich, ∀ ⦃ρ χ χ₀⦄, D.Localises i T.1 T.2 ρ χ χ₀ →
      D.IsFibreTest i N f ψ U T.1 χ₀ 1 fun M => N.test T.2 f (D.special (B.prime J) ∘ i) χ (ρ (T.1.cone (D.fibre J) M)) := by
  have b := D.band_mem_div m
  replace adm : 𝒜.Admits f.support ((D.band ψ ⊓ U) ∘ i) c :=
    admits_of_le adm (comp _ (inf_div b u)) (fun p => le_min (D.band_nonneg h m _) (adm.nonneg p)) fun _ => min_le_right ..
  obtain ⟨_, s⟩ := x.admits
  have both := admits_of_le s (inf_div s.div adm.div) (le_inf s.nonneg adm.nonneg) inf_le_left
  filter_upwards [((D.restricts (i := i) h J m).and ((eventually_div (D.fibre_div J)).and (eventually_inf (D.fibre_div J) (sub_mem b u)))).prod_mk <|
    (D.isTest_special N bdd x).and <| (eventually_inf s.div adm.div).and <| (N.test_mono s both x.rapid.1 le_rfl 1 fun p _ => by simp).and
      (N.test_mono adm both x.rapid.1 le_rfl 1 fun p _ => by rw [Nat.cast_one, one_mul]; exact min_le_right ..),
    (D.same_degree J).prod_mk (N.isFar adm x.rapid.1 le_rfl)]
  rintro T ⟨⟨⟨on, res⟩, d, inf⟩, test, inf', e, e'⟩ ⟨deg, far⟩ ρ χ χ₀ l
  obtain ⟨⟨_, t⟩, a, euler⟩ := And.intro (test l) l.isTest
  replace euler {Q} : T.2.IsTest Q a χ := euler.mono fun _ _ => trivial
  have k := l.restricts (B.prime J)
  have eff : T.1.Eff _ := ⟨d, D.fibre_nonneg J⟩
  refine ⟨fun _ _ _ e a b c => k.additive t.1 (T.1.cone_ext eff e) (on a) (on b) (on c), fun {M} o => ?_, _, _, χ, res l inf_le_left,
    ⟨euler.1, fun l => far l a χ euler⟩, fun M o => ?_⟩ <;> have s := on (o.mono fun _ _ => min_le_left ..)
  · refine t.1.zero (k.liesOn s s) ((k.liesOn s (inf _ (liesOn_cone eff M) ((thick_liesOn _).cone eff (o.mono fun _ _ => min_le_right ..)))).mass_eq ?_)
    exact fun p => not_lt.1 fun q => (le p (lt_min_iff.1 q).1).not_gt (sub_pos.1 (lt_min_iff.1 q).2)
  have s' := inf' _ (k.liesOn s s) (k.liesOn s ((thick_liesOn _).cone eff o))
  exact ⟨by rw [l.euler s, deg thick_top l.total.choose_spec trivial, one_mul], (e a χ euler _ s').symm.trans (e' a χ euler _ s')⟩

include lift

theorem test_cone {J J'} (j : B.prime J ∉ S) (j' : B.prime J' ∉ S) (x : D.HasTest i N (B.prime J) f) (x' : D.HasTest i N (B.prime J') f) (m : ψ ∈ 𝒯)
    (own : D.IsOwn i S 𝒜 ψ f) : ∀ᶠ T in Y.rich ×ˢ Y'.rich, ∀ ⦃ρ χ χ₀ M⦄, D.Localises i T.1 T.2 ρ χ χ₀ → T.1.LiesOn (D.band ψ) M →
      N.test T.2 f (D.special (B.prime J) ∘ i) χ (ρ (T.1.cone (D.fibre J) M)) = N.test T.2 f (D.special (B.prime J') ∘ i) χ (ρ (T.1.cone (D.fibre J') M)) := by
  obtain ⟨_, c, adm, le⟩ := own
  obtain ⟨U, u, rfl⟩ := lift _ adm.div
  filter_upwards [D.isFibreTest_cone N comp h bdd x m u adm (le J j), D.isFibreTest_cone N comp h bdd x' m u adm (le J' j'),
    (D.fibre_eq (f := f) N lift comp m u).prod_inl Y'.rich] with T a b e ρ χ χ₀ M l o using (e (a l) (b l) o).trans (one_mul _)

omit lift h in
theorem test_congr (x : D.HasTest i N 𝔭 f) (y : D.HasTest i N 𝔭 g) (m : ψ ∈ 𝒯)
    (e : ∀ j p, 0 < D.band ψ (i p) → 0 < (𝒜.patch j).e p → f (𝒜.point j p) = g (𝒜.point j p)) : ∀ᶠ T' in Y'.rich, ∀ ⦃T ρ χ χ₀ M⦄, D.Localises i T T' ρ χ χ₀ →
      T.LiesOn (D.special 𝔭) M → T.LiesOn (D.band ψ) M → N.test T' f (D.special 𝔭 ∘ i) χ (ρ M) = N.test T' g (D.special 𝔭 ∘ i) χ (ρ M) := by
  obtain ⟨⟨c, a⟩, c', b⟩ := And.intro x.admits y.admits
  have up {𝒮 c d} (a : 𝒜.Admits 𝒮 (D.special 𝔭 ∘ i) c) (l : c ≤ d) (j p q o m) := (a.le j p q o m).trans <|
    mul_le_mul_of_nonneg_right l (nonneg_of_mul_nonneg_right ((a.nonneg p).trans (a.le j p q o m)) a.pos)
  have s : 𝒜.Admits (f.support ∪ g.support) _ (max c c') :=
    ⟨a.1, a.2, lt_max_of_lt_left a.3, fun j p q o m => m.elim (up a (le_max_left ..) j p q o) (up b (le_max_right ..) j p q o)⟩
  filter_upwards [N.linear bdd s x.concave ⟨x.rapid.1, Set.subset_union_left, x.rapid.3⟩ ⟨y.rapid.1, Set.subset_union_right, y.rapid.3⟩ 1 (-1),
    N.vanishes (f := f - g) s (sub_mem x.rapid.1 y.rapid.1) (Function.support_sub ..) (comp _ (D.band_mem_div m)) le_rfl
      fun j p u v _ n => (n (sub_eq_zero.2 (e j p u v))).elim] with T' lin zero T ρ χ χ₀ M l u v
  obtain ⟨a, t⟩ := l.isTest
  have k := (l.restricts 𝔭).liesOn u u
  have := lin a χ (t.mono fun _ _ => trivial) _ k
  rw [one_smul, neg_one_smul, ← sub_eq_add_neg, zero a χ (t.mono fun _ _ => trivial) _ k ((l.restricts 𝔭).liesOn u v)] at this
  linarith

theorem primeTests_far [Countable 𝒯] (count : A.Countable) (good : ∀ J ∈ A, B.prime J ∉ S) {g : ℝ → L → ℝ} (few : (Set.range g).Countable)
    (test : ∀ 𝔭 ∉ S, ∀ s, D.HasTest i N 𝔭 (g s)) (own : ∀ s, ∀ ψ ∈ 𝒯, Window r s ψ → D.IsOwn i S 𝒜 ψ (g s))
    (agree : ∀ s s', ∀ ψ ∈ 𝒯, Window r s ψ → Window r s' ψ → ∀ j p, 0 < D.band ψ (i p) → 0 < (𝒜.patch j).e p → g s (𝒜.point j p) = g s' (𝒜.point j p)) :
    ∀ᶠ T in Y.rich ×ˢ Y'.rich, ∀ ⦃ρ χ χ₀⦄, D.Localises i T.1 T.2 ρ χ χ₀ → D.ArePrimeTests A r T.1 fun 𝔭 s => N.test T.2 (g s) (D.special 𝔭 ∘ i) χ ∘ ρ := by
  have := count.to_subtype; have := few.to_subtype
  have has (J : A) (f : Set.range g) : D.HasTest i N (B.prime J) f := f.2.elim fun s e => e ▸ test _ (good J J.2) s
  have a (J f) := D.isTest_special N bdd (has J f)
  have b (J J' : A) (f) (ψ : 𝒯) := eventually_imp_distrib_left.2 (D.test_cone N lift comp h bdd (good J J.2) (good J' J'.2) (has J f) (has J' f) ψ.2)
  have c (J f f') (ψ : 𝒯) := eventually_imp_distrib_left.2 (D.test_congr N comp bdd (has J f) (has J f') ψ.2)
  have d (J : A) (ψ : 𝒯) := (D.restricts (i := i) h J ψ.2).and ((eventually_div (D.fibre_div J)).and (eventually_div (D.band_mem_div ψ.2)))
  simp only [← eventually_countable_forall] at a b c d
  filter_upwards [a.prod_inr Y.rich, b, c.prod_inr Y.rich, d.prod_inl Y'.rich] with T a b c d ρ χ χ₀ l
  refine ⟨fun J j s => l.comp (a ⟨J, j⟩ ⟨_, s, rfl⟩ l).choose_spec, fun J j J' j' ψ m s s' w w' M => ?_⟩
  have e : T.1.Eff (D.band ψ) := ⟨(d ⟨J, j⟩ ⟨ψ, m⟩).2.2, D.band_nonneg h m⟩
  have on := liesOn_cone e M
  have eff {J} (j : J ∈ A) : T.1.Eff (D.fibre J) := ⟨(d ⟨J, j⟩ ⟨ψ, m⟩).2.1, D.fibre_nonneg J⟩
  rw [box, box, T.1.cone_comm e (eff j), T.1.cone_comm e (eff j')]
  exact (b ⟨J, j⟩ ⟨J', j'⟩ ⟨_, s, rfl⟩ ⟨ψ, m⟩ (own s ψ m w) l on).trans <| c ⟨J', j'⟩ ⟨_, s, rfl⟩ ⟨_, s', rfl⟩ ⟨ψ, m⟩ (agree s s' ψ m w w') l
    ((d ⟨J', j'⟩ ⟨ψ, m⟩).1.1 on) ((thick_liesOn _).cone (eff j') on)

end Base

end FormsAsCovers.Period
