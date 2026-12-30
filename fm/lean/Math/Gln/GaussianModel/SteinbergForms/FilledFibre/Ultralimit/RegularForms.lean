import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.SectionFractions
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.WallValuations

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Roots Shtuka)
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {G I : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {𝔸 : I → Set (Roots ℂ_[ℓ])} {D E : Divisor n} {a b : I → G × Shtuka Cl n → Bop K} {W W' : Finset (Wall n)}

variable (𝒰 𝔸) in
def points (W : Finset (Wall n)) : Set (I → G × Shtuka Cl n) := {x | Proper 𝒰 𝔸 x ∧ Avoids 𝒰 (W ∪ .range (Function.uncurry Wall.coord)) x}

theorem points_anti (l : W ≤ W') : points (G := G) 𝒰 𝔸 W' ⊆ points 𝒰 𝔸 W := fun _ h => ⟨h.1, h.2.mono (Set.union_subset_union_left _ l)⟩

theorem exists_regions [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] (W : Finset (Wall n)) :
    ∃ C : ℕ → I → Set (G × Shtuka Cl n), ∀ x, x ∈ points 𝒰 𝔸 W ↔ ∃ k, ∀ᶠ i in 𝒰, x i ∈ C k i := by
  let E := CompactExhaustion.choice G
  refine ⟨fun k i => {x | x.1 ∈ E k ∧ 1 / (k + 1) ≤ 1 - ‖x.2.entry‖ ∧ x.2.base ∈ 𝔸 i ∧ ∀ l ∈ (W ∪ .range (Function.uncurry Wall.coord) : Set (Wall n)),
    1 / (k + 1) ≤ l.abs x.2}, fun x => ⟨fun ⟨⟨⟨C, c, m⟩, ⟨r, l, e⟩, b⟩, w⟩ => ?_, fun ⟨k, h⟩ => ⟨⟨⟨_, E.isCompact k, h.mono fun _ h => h.1⟩,
      ⟨1 - 1 / (k + 1), sub_lt_self _ (by positivity), h.mono fun _ h => le_sub_comm.1 h.2.1⟩, h.mono fun _ h => h.2.2.1⟩,
      fun l m => ⟨1 / (k + 1), by positivity, h.mono fun _ h => h.2.2.2 l m⟩⟩⟩⟩
  obtain ⟨j, s⟩ := E.exists_superset_of_isCompact c
  have F := W.finite_toSet.union (Set.finite_range (Function.uncurry Wall.coord))
  choose! δ d w using w
  obtain ⟨k, x, y, z⟩ := ((eventually_ge_atTop j).and ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (sub_pos.2 l)).and
    (F.eventually_all.2 fun l m => tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (d l m)))).exists
  exact ⟨k, by filter_upwards [m, e, b, F.eventually_all.2 w] with i m e b w using ⟨E.subset x (s m), by linarith, b, fun l m => (z l m).trans (w l m)⟩⟩

theorem Limit.mul_sub_null {x y u v : I → Bop K} (h : x - y ∈ null K 𝒰) (k : u - v ∈ null K 𝒰) (p : Limited 𝒰 x) (q : Limited 𝒰 v) :
    x * u - y * v ∈ null K 𝒰 := fun t δ d => by
  obtain ⟨⟨r, p⟩, s, q⟩ := And.intro p.exists_le q.exists_le
  filter_upwards [p, q, h (t - s) _ (half_pos d), k (t - r) _ (half_pos d)] with i p q h k
  exact add_halves δ ▸ ((h.mul_right q).add (k.mul_left p)).of_eq (by dsimp; noncomm_ring)

variable (K 𝒰) in
structure Scene (Γ : Subgroup (G × SL(n, ℚ_[ℓ]))) extends Germs K 𝒰 (G × Shtuka Cl n) (Divisor n) where
  disc : I → Set (Roots ℂ_[ℓ])
  slope : ℝ
  based : Based 𝒰 disc slope
  incl {D E : Divisor n} {W : Finset (Wall n)} : D ≤ E → D.support ⊆ W → E.support ⊆ W →
    ∃ A, Limited 𝒰 A ∧ toGerms.Acts (points 𝒰 disc W) 1 (fun _ => D) (fun _ => E) 1 A

namespace Scene
variable {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} (Z : Scene K 𝒰 Γ)

structure Plain (F : Divisor n) (a : I → G × Shtuka Cl n → Bop K) : Prop where
  sites : ∃ S ⊆ Z.sitesᶜ, S.Countable ∧ ∀ i x, (a i x).On S
  bounded : ∃ C, ∀ᶠ W in atTop, ∀ x ∈ points 𝒰 Z.disc W, ∀ᶠ i in 𝒰, Bop.Deep (C - Finsupp.linearCombination ℝ (limOrd 𝒰 x) F) (a i (x i))
  acts : ∀ᶠ W in atTop, ∀ D E, D.support ⊆ W → E - D = F → ∃ A, Limited 𝒰 A ∧ Z.Acts (points 𝒰 Z.disc W) a (fun _ => D) (fun _ => E) 1 A
  near : ∃ N ∈ Z.near, ∀ᶠ W in atTop, ∀ x ∈ points 𝒰 Z.disc W, ∀ y ∈ points 𝒰 Z.disc W, ∀ γ ∈ Γ,
    (∀ᶠ i in 𝒰, (i, (γ.1 * (x i).1, γ.2 • (x i).2), y i) ∈ N) → (fun i => a i (y i)) - (fun i => a i (x i)) ∈ null K 𝒰

namespace Plain
variable {Z}

theorem limited (h : Z.Plain D a) : ∀ᶠ W in atTop, ∀ x ∈ points 𝒰 Z.disc W, Limited 𝒰 fun i => a i (x i) :=
  let ⟨S, _, c, o⟩ := h.sites; let ⟨_, h⟩ := h.bounded; h.mono fun _ h x m => ⟨⟨S, c, fun _ => o ..⟩, _, h x m⟩

theorem const {c} (h : Limited 𝒰 c) (o : ∀ i, (c i).On Z.sitesᶜ) : Z.Plain 0 fun i _ => c i where
  sites := let ⟨S, s, p⟩ := h.sites; ⟨S ∩ _, Set.inter_subset_right, s.mono Set.inter_subset_left, fun i _ => On.inter (p i) (o i)⟩
  bounded := h.exists_le.imp fun _ h => by simp [h]
  acts := .of_forall fun _ _ _ _ e => ⟨c, h, by simpa only [sub_eq_zero.1 e, mul_one] using Germs.Acts.const c 1⟩
  near := ⟨_, univ_mem, by simp⟩

theorem one (h : 0 ≤ D) : Z.Plain D 1 where
  sites := ⟨∅, by simp⟩
  bounded := ⟨D.sum fun l c => c * -(sideSize Z.slope l.side * Real.logb ℓ ‖l.form‖ + 1),
    (eventually_ge_atTop D.support).mono fun W s x m => .of_forall fun _ => Bop.Deep.one.mono <| sub_nonpos.2 <| Finsupp.sum_le_sum fun l k =>
    mul_le_mul_of_nonneg_left (ge_of_tendsto (Z.based.tendsto_ord m.1 m.2 (.inl (s k))) (Z.based.le_ord m.1 m.2 (.inl (s k)))) (h l)⟩
  acts := (eventually_ge_atTop D.support).mono fun W s F E l e => by
    classical exact eq_add_of_sub_eq e ▸ Z.incl (by simpa) l (Finsupp.support_add.trans (Finset.union_subset s l))
  near := ⟨_, univ_mem, by simp⟩

theorem map₂ {f : Bop K → Bop K → Bop K} (o : ∀ {S x y}, x.On S → y.On S → (f x y).On S) (h : Z.Plain D a) (k : Z.Plain E b) :
    ∃ S ⊆ Z.sitesᶜ, S.Countable ∧ ∀ i x, (f (a i x) (b i x)).On S :=
  let ⟨_, l, s, p⟩ := h.sites; let ⟨_, m, t, q⟩ := k.sites; ⟨_, Set.union_subset l m, s.union t, fun i x => o (On.inl (p i x)) (On.inr (q i x))⟩

protected theorem add (h : Z.Plain D a) (k : Z.Plain D b) : Z.Plain D (a + b) where
  sites := map₂ .add h k
  bounded := let ⟨C, h⟩ := h.bounded; let ⟨B, k⟩ := k.bounded; ⟨min C B, by
    filter_upwards [h, k] with W h k x m
    filter_upwards [h x m, k x m] with i h k using (h.mono (by simp)).add (k.mono (by simp))⟩
  acts := by
    filter_upwards [h.acts, k.acts] with W h k E F s e
    obtain ⟨⟨A, p, h⟩, B, q, k⟩ := And.intro (h E F s e) (k E F s e)
    exact ⟨_, p.add q, h.add k⟩
  near := let ⟨_, p, h⟩ := h.near; let ⟨_, q, k⟩ := k.near; ⟨_, inter_mem p q, by
    filter_upwards [h, k] with W h k x m y l γ g e
    convert add_mem (h x m y l γ g (e.mono fun _ => And.left)) (k x m y l γ g (e.mono fun _ => And.right)) using 1
    ext1; dsimp; abel⟩

protected theorem mul (h : Z.Plain D a) (k : Z.Plain E b) : Z.Plain (D + E) (a * b) where
  sites := map₂ .mul h k
  bounded := let ⟨C, h⟩ := h.bounded; let ⟨B, k⟩ := k.bounded; ⟨C + B, by
    filter_upwards [h, k] with W h k x m
    filter_upwards [h x m, k x m] with i h k using h.mul k (by rw [map_add]; linarith)⟩
  acts := by
    classical
    obtain ⟨S, u, -, o⟩ := h.sites
    filter_upwards [h.acts, k.acts, h.limited, eventually_ge_atTop E.support] with W h k l w P Q s e
    obtain ⟨A, p, h⟩ := h (E + P) Q (Finsupp.support_add.trans (Finset.union_subset w s)) (by rw [eq_add_of_sub_eq e]; abel)
    obtain ⟨B, q, k⟩ := k P (E + P) s (by simp)
    exact ⟨_, p.mul q, .mul (one_mul B ▸ h.right q) k l fun i x => (o i x).mono u⟩
  near := let ⟨_, p, h'⟩ := h.near; let ⟨_, q, k'⟩ := k.near; ⟨_, inter_mem p q, by
    filter_upwards [h', k', h.limited, k.limited] with W h k u v x m y l γ g e
    exact mul_sub_null (h x m y l γ g (e.mono fun _ => And.left)) (k x m y l γ g (e.mono fun _ => And.right)) (u y l) (v x m)⟩

protected theorem neg (h : Z.Plain D a) : Z.Plain D (-a) := by
  simpa [Pi.mul_def, Pi.neg_def] using (const (.const (-1)) fun _ => Bop.On.one.neg).mul h

protected theorem zero : Z.Plain D 0 :=
  ⟨⟨∅, by simp⟩, ⟨0, by simp [Bop.Deep.zero]⟩, .of_forall fun _ _ _ _ _ => ⟨0, .const 0, .zero_left⟩, _, univ_mem, by simp⟩

protected theorem perm {τ : Equiv.Perm Site} (h : Z.Plain D a) (f : ∀ s ∈ Z.sites, τ s = s) : Z.Plain D (τ • a) := by
  obtain ⟨⟨S, l, c, o⟩, ⟨C, b⟩, h, N, m, k⟩ := h
  refine ⟨⟨_, (Set.image_mono l).trans (by rw [Set.image_compl_eq τ.bijective, Site.image_of_fix f]), c.image τ, fun i x => (o i x).perm τ⟩,
    ⟨C, b.mono fun _ b x m => (b x m).mono fun _ b => b.perm τ⟩, h.mono fun _ h D E s e => ?_,
    N, m, k.mono fun _ k x m y l γ g e t δ d => (k x m y l γ g e t δ d).mono fun _ h => (h.perm τ).of_eq (by simp [smul_sub])⟩
  obtain ⟨A, l, h⟩ := h D E s e
  exact ⟨τ • A, l.perm τ, by simpa using h.perm f⟩

end Plain

def regular (D : Divisor n) : AddSubgroup (I → G × Shtuka Cl n → Bop K) where
  carrier := {a | ∀ g : G × SL(n, ℚ_[ℓ]), Z.Plain (D.mapDomain (g.2 • ·)) fun i => a i ∘ shift g}
  zero_mem' _ := .zero
  add_mem' {a b} h k g := Plain.add (a := fun i => a i ∘ shift g) (b := fun i => b i ∘ shift g) (h g) (k g)
  neg_mem' {a} h g := Plain.neg (a := fun i => a i ∘ shift g) (h g)

variable {Z} in
theorem plain (h : a ∈ Z.regular D) : Z.Plain D a := by
  simpa only [Prod.snd_one, one_smul, ← Function.id_def, Finsupp.mapDomain_id, shift_one, Function.comp_id] using h 1

variable {Z} in
theorem shift_mem (h : a ∈ Z.regular D) (g : G × SL(n, ℚ_[ℓ])) : (fun i => a i ∘ shift g) ∈ Z.regular (D.mapDomain (g.2 • ·)) := fun k => by
  simpa only [← Finsupp.mapDomain_comp, Function.comp_def, Prod.snd_mul, mul_smul, shift_mul] using h (k * g)

variable [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]

abbrev regulars : RegularFormGerms n K 𝒰 (G × Shtuka Cl n) (SL(n, ℚ_[ℓ]) × (Fin 2 → Fin n → ℝ)) where
  toGerms := Z.toGerms
  pts := points 𝒰 Z.disc
  pts_anti _ _ := points_anti
  exists_regions := exists_regions
  ord := limOrd 𝒰
  ord_coord := ⟨∅, fun x _ => limOrd_coord x⟩
  metric := limMetric 𝒰
  gauss := (1, 0)
  gauss_metric := limMetric_gauss
  regular := Z.regular
  regular_mono D E l a h g := by simpa using (Plain.one (sub_nonneg.2 (Finsupp.mapDomain_mono (f := (g.2 • ·)) l))).mul (h g)
  const_mem h o _ := .const h o
  mul_mem h k g := by rw [Finsupp.mapDomain_add]; exact (h g).mul (k g)
  perm_mem h f g := (h g).perm f
  exists_on h := (plain h).sites
  bounded h := let ⟨C, h⟩ := (plain h).bounded; ⟨-C, by simpa [Bop.Deep, neg_add_eq_sub] using h.exists⟩
  clear W a := ∀ x ∈ points 𝒰 Z.disc W, (Limited 𝒰 fun i => a i (x i)) ∧ ∃ N ∈ Z.near, ∀ y ∈ points 𝒰 Z.disc W, ∀ γ ∈ Γ,
    (∀ᶠ i in 𝒰, (i, (γ.1 * (x i).1, γ.2 • (x i).2), y i) ∈ N) → (fun i => a i (y i)) - (fun i => a i (x i)) ∈ null K 𝒰
  clear_one _ _ _ := ⟨.const 1, _, univ_mem, by simp⟩
  clear_of_mem h := let ⟨N, m, k⟩ := (plain h).near; (k.and (plain h).limited).mono fun _ h x p => ⟨h.2 x p, N, m, h.1 x p⟩
  acts h := (plain h).acts

end Scene
end SteinbergForms.Filling
