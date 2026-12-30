import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.Limit
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.SystemField

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Equiv DeFinettiTheory Filter
open Curve (sites)
open GaussianFoundations.Laurent (Op)
open scoped Pointwise Classical

variable {π ρ g : Perm Site} {S T : Set Site}

theorem moved_conj (g π : Perm Site) : {s | (g * π * g⁻¹) s ≠ s} = g '' {s | π s ≠ s} := by ext; simp [Equiv.eq_symm_apply]

theorem conj_eq (f : ∀ s, π s ≠ s → g s = s) : g * π * g⁻¹ = π := (Perm.Disjoint.commute fun s => or_iff_not_imp_right.2 (f s)).mul_inv_cancel

theorem exists_finitary (g : Perm Site) (A : Finset Site) : ∃ π : Perm Site, {s | π s ≠ s}.Finite ∧ (∀ s, g s = s → π s = s) ∧ ∀ s ∈ A, π s = g s := by
  induction A using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert a A _ h =>
    obtain ⟨π, f, p, q⟩ := h
    have := π.injective; have := g.injective
    exact ⟨Equiv.swap (π a) (g a) * π, ((f.insert (π a)).insert (g a)).subset fun s => by simp; grind, fun s => by simp; grind, by simp; grind⟩

namespace Tests.Tower

variable {K : Lin} [Tensor K] [Datum] [ValuedField K] {𝒯 : Tests K} (Z : 𝒯.Tower) {I J : Finset (Curve 𝒯.B)} {P Q : K.Sub Unit}

theorem pair_and_pr_union_of_disjoint (p : 𝒯.Mem I P) (q : 𝒯.Mem J Q) (i : sites I ⊆ S) (j : sites J ⊆ T) (o : On S P) (o' : On T Q) (d : Disjoint S T) :
    𝒯.Pair (I ∪ J) (P ⊓ J.inf 𝒯.V) (Q ⊓ I.inf 𝒯.V) ∧ Z.pr (I ∪ J) (P ⊓ J.inf 𝒯.V) = Z.pr I P := by
  have t := (𝒯.mul p q i (j.trans d.subset_compl_left) o o (On.compl o' d)).2.1
  refine ⟨t, ?_⟩
  rw [← Z.pr_inf_eq_of_subset (P := P) Finset.subset_union_left (𝒯.apart t) (On.compl o (d.symm.mono_left ((Curve.sites_mono (by grind)).trans j))),
    Finset.inf_union, ← inf_assoc, inf_eq_left.2 (𝒯.le p)]

def gen (S : Set Site) : Set (Perm Site → Op Z.N) :=
  {r | ∃ (a : Bop K) (π : Perm Site), a.On S ∧ {s | π s ≠ s}.Finite ∧ {s | π s ≠ s} ⊆ S ∧ r = fun g => Z.κ (g • a) * Z.τ (g * π * g⁻¹)}

def test (S : Set Site) : Set (Perm Site → Z.N.Sub Unit) :=
  {X | ∃ I P, 𝒯.Mem I P ∧ sites I ⊆ S ∧ On S P ∧ X = fun g => Z.pr (g • I) (perm g P)}

theorem κ_mem {a : Bop K} (o : a.On S) : (fun g : Perm Site => Z.κ (g • a)) ∈ Z.gen S := ⟨a, 1, o, by simp⟩

variable [SaturatedField K]

theorem inner (g : Perm Site) {R : Set Site} (c : R.Countable) (f : ∀ s ∈ R, g s = s) : ∃ l : Filter (Perm Site → Op Z.N),
    (∃ᶠ θ in l, IsUnit (θ 1) ∧ ∃ S ⊆ Rᶜ, S.Countable ∧ θ ∈ Z.gen S) ∧ ∀ S : Set Site, S.Countable →
      (∀ r ∈ Z.gen S, ∀ᶠ θ in l, θ 1 * r 1 = r g * θ 1) ∧ ∀ P ∈ Z.test S, ∀ᶠ θ in l, turn (θ 1).graph (P 1) = P g := by
  choose U u o using Bop.exists_on (K := K)
  choose θ norm off ex using fun t : Finset (Bop K × Finset (Curve 𝒯.B)) => exists_exchanges g c f (fun p : t => p.1.1) (H := (sites ·.1.2))
    (U := fun p => U p.1.1 \ sites p.1.2) (fun _ => Curve.countable_sites 𝒯.countable _) (fun _ => (u _).mono Set.sdiff_subset)
    (fun _ => Set.disjoint_sdiff_right) fun _ => (o _).mono (by simp)
  choose π fin fix eq using exists_finitary g
  have req (p : Bop K × Finset (Curve 𝒯.B)) (A : Finset Site) : ∀ᶠ t : Finset _ × Finset Site in atTop, p ∈ t.1 ∧ A ⊆ t.2 :=
    (eventually_ge_atTop ({p}, A)).mono fun _ l => ⟨l.1 (by simp), l.2⟩
  have unit (t : Finset _ × Finset Site) : IsUnit (Z.κ (θ t.1) * Z.τ (π t.2)) := by
    have : {s | (π t.2)⁻¹ s ≠ s}.Finite := (fin t.2).subset fun s => mt fun e => by simp [Equiv.symm_apply_eq, e]
    exact ((θ t.1).isUnit.map Z.κ).mul (isUnit_iff_exists.2 ⟨Z.τ (π t.2)⁻¹, by simp [← Z.τ_mul (fin _) this], by simp [← Z.τ_mul this (fin _)]⟩)
  refine ⟨atTop.map fun t : Finset _ × Finset Site => fun k : Perm Site => Z.κ (k • (θ t.1).1) * Z.τ (k * π t.2 * k⁻¹),
    frequently_map.2 (.of_forall fun t => ⟨by simpa using unit t, ?_⟩), fun S _ => ⟨?_, ?_⟩⟩
  · obtain ⟨S, l, c, o⟩ := (off t.1).exists_countable
    exact ⟨S ∪ {s | π t.2 s ≠ s}, Set.union_subset l fun s n m => n (fix _ _ (f s m)), c.union (fin _).countable, _, _, o.mono le_sup_left, fin _,
      le_sup_right, rfl⟩
  · rintro _ ⟨a, ρ, -, r, -, rfl⟩
    refine eventually_map.2 ((req (a, ∅) r.toFinset).mono fun t m => ?_)
    have x : θ t.1 * a = g • a * θ t.1 := by simpa using ex t.1 ⟨_, m.1⟩ 1 g (by simp) (by simp) (by simp [Bop.On])
    have y : π t.2 * ρ = g * ρ * g⁻¹ * π t.2 := by
      nth_rw 2 [← conj_eq (π := ρ) (g := g⁻¹ * π t.2) fun s n => by simp [eq _ s (m.2 (by simpa))]]; group
    simp only [one_smul, one_mul, inv_one, mul_one]
    rw [(Z.commute_κ_τ ..).symm.mul_mul_mul_comm, (Z.commute_κ_τ (θ t.1) _).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, ← Z.τ_mul (fin _) r,
      ← Z.τ_mul (moved_conj g ρ ▸ r.image g) (fin _), x, y]
  · rintro _ ⟨I, P, p, -, -, rfl⟩
    obtain ⟨e, -, -, rfl⟩ := Bop.exists_proj P
    refine eventually_map.2 ((req (e, I) (I.image 𝒯.key)).mono fun t m => ?_)
    have q := (𝒯.copy g p).1
    simp only [one_smul, one_mul, inv_one, mul_one, perm_one]
    refine eq_of_le_of_rk_le ((turn_eq_image ..).trans_le (Z.image_pr_le p q (norm _) (fin _) ?_)) ?_
    · filter_upwards [p.eventually, q.eventually, 𝒯.eventually_subset (u e), 𝒯.eventually_subset ((u e).image g),
        𝒯.eventually_on (Bop.val (θ t.1).1).graph, 𝒯.eventually_group (fin t.2)] with T ⟨f, _⟩ ⟨f', _⟩ l l' x y ρ r
      exact Stage.Fits.image_hide ⟨f.1, f.2, l⟩ (mul_mem r y) ⟨f'.1, f'.2, l'⟩ r
        (fun c n => congrArg ρ (eq _ _ (m.2 (Finset.mem_image_of_mem _ n)))) (ex t.1 ⟨_, m.1⟩) x (Class.HasMap.image (o e) (Class.top _))
    · rw [rk_turn_graph (unit t), Z.rank_auxSub_eq p, Z.rank_auxSub_eq q, p.share_copy]

def symmetric : Symmetric Z.N where
  gen := Z.gen
  test := Z.test
  gen_mono _ _ l _ := fun ⟨a, π, o, f, s, e⟩ => ⟨a, π, o.mono l, f, s.trans l, e⟩
  test_mono _ _ l _ := fun ⟨I, P, p, s, o, e⟩ => ⟨I, P, p, s.trans l, On.mono o l, e⟩
  gen_copy h _ := fun ⟨_, π, o, f, s, e⟩ => ⟨_, h * π * h⁻¹, o.perm h, moved_conj h π ▸ f.image h, moved_conj h π ▸ Set.image_mono s,
    by simp [e, mul_smul, mul_assoc]⟩
  test_copy h _ := fun ⟨_, _, p, s, o, e⟩ => ⟨_, _, (𝒯.copy h p).1, by simpa, On.image o h, by simp [e, mul_smul, perm_mul]⟩
  gen_fixed f _ := fun ⟨_, π, o, _, s, e⟩ => by simp [e, o.fixed f, conj_eq (π := π) fun _ n => f _ (s n)]
  test_fixed f _ := fun ⟨_, _, _, s, o, e⟩ => by simp [e, On.fixed o f, Curve.smul_eq fun _ n => f _ (s n)]
  top _ := ⟨∅, _, 𝒯.frames (by simp [Curve.Apart]), by simp, by simp, by simpa [funext_iff] using (Z.pr_inf_eq_top (I := ∅) (by simp [Curve.Apart])).symm⟩
  commute d := by
    rintro _ ⟨a, π, o, f, s, rfl⟩ _ ⟨b, ρ, o', f', s', rfl⟩
    have : Commute (Z.τ π) (Z.τ ρ) := by
      rw [commute_iff_eq, ← Z.τ_mul f f', ← Z.τ_mul f' f,
        (Perm.Disjoint.commute fun x => or_iff_not_and_not.2 fun n => Set.disjoint_left.1 d (s n.1) (s' n.2)).eq]
    simpa using (((o.commute o' d).map Z.κ).mul_right (Z.commute_κ_τ a ρ)).mul_left ((Z.commute_κ_τ b π).symm.mul_right this)
  stable d := by
    rintro _ ⟨a, π, o, -, s, rfl⟩ _ ⟨I, P, p, i, o', rfl⟩
    simp only [one_smul, one_mul, inv_one, mul_one, perm_one]
    obtain ⟨X, e, k⟩ := Z.exists_stable p (On.compl o' d)
    refine fun x m => Z.stable_κ (X := Z.pr I P)
      (fun b h => e ▸ Z.stable_op ((k.and (Z.always (𝒯.eventually_on (Bop.val b).graph))).mono fun _ k => k.1 b h k.2)) o _
      (Z.stable_op (r := swap π) (.of_forall fun j y m => Power.mem_sum.2 fun ρ => ?_) x m)
    convert Power.mem_sum.1 m (if m : π ∈ j.1.group then ρ * ⟨π, m⟩ else ρ) using 2; swap; rfl
    refine j.1.hide_congr fun c n => ?_
    have : π (𝒯.key c) = 𝒯.key c := by_contra fun h => Set.disjoint_left.1 d (s h) (i (Curve.mem_sites n _))
    split_ifs <;> simp [this]
  apart d := by
    rintro _ ⟨I, P, p, i, o, rfl⟩ _ ⟨J, Q, q, j, o', rfl⟩
    have m (g : Perm Site) := Set.disjoint_image_of_injective g.injective d
    have a (g : Perm Site) := Z.pair_and_pr_union_of_disjoint (𝒯.copy g p).1 (𝒯.copy g q).1 (by simpa) (by simpa) (On.image o g) (On.image o' g) (m g)
    have b (g : Perm Site) := (Z.pair_and_pr_union_of_disjoint (𝒯.copy g q).1 (𝒯.copy g p).1 (by simpa) (by simpa) (On.image o' g) (On.image o g) (m g).symm).2
    have e (g : Perm Site) := Z.pr_inf_and_pr_sup (a g).1
    simp only [Finset.union_comm (_ • J)] at b
    simp only [(a _).2, b] at e
    have t := (Z.pair_and_pr_union_of_disjoint p q i j o o' d).1
    have x := (On _).inf (On.inl o) (On.inr (On.mono (𝒯.on_V J) j))
    have y := (On _).inf (On.inr o') (On.inl (On.mono (𝒯.on_V I) i))
    have s := Curve.sites_union.trans_subset (Set.union_subset_union i j)
    refine ⟨⟨_, _, t.inf, s, (On _).inf x y, funext fun g => ?_⟩, ⟨_, _, t.sup, s, (On _).sup x y, funext fun g => ?_⟩, ?_⟩
    iterate 2 simp only [Hom.map_inf, Hom.map_sup, perm_V, Finset.smul_finset_union, e, Pi.inf_apply, Pi.sup_apply]
    have c := j.trans d.subset_compl_left
    rw [← (e 1).1]
    simp only [one_smul, perm_one, Z.rank_auxSub_eq, t.inf, p, q, share]
    rw [div_mul_div_comm, ← (𝒯.mul p q i c o o (On.compl o' d)).2.2, Finset.inf_union,
      (𝒯.mul (𝒯.frames (𝒯.apart p)) (𝒯.frames (𝒯.apart q)) i c (On.mono (𝒯.on_V I) i) (On.mono (𝒯.on_V I) i) (On.mono (𝒯.on_V J) c)).2.2]
    congr 2; have := 𝒯.le p; have := 𝒯.le q; order
  inner := Z.inner

end Tests.Tower

end SteinbergRankThree.Bundles
