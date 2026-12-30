import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.TwistPair
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.StatementTransfer

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Filter Topology
open SteinbergRankThree.Statement (charAt)
open Automorphic.Local (values)

section
variable [Datum] {f : Frame} {φ : AlgebraAdelesˣ → ℂ} {α : Place F → Fin n → ℂ} {S : Finset (Place F)} {x : AlgebraAdelesˣ}

abbrev Frame.enlarge (f : Frame) (l : f.S ⊆ S) : Frame := ⟨S, fun v h => f.ι v (mt (@l v) h), fun d => (f.integral d).mono fun _ k _ => k _⟩

theorem IsForm.enlarge (h : IsForm f α φ) (l : f.S ⊆ S) : IsForm (f.enlarge l) α φ := ⟨h.1, h.central, fun v _ => h.satake v _, fun v k => h.norm v (mt (@l v) k)⟩

theorem exists_isForm (f : Statement.Eigenform n F D) (l : f.S ⊆ S) (one : ∀ v ∉ S, ∀ i, ‖f.α v i‖ = 1) : ∃ g φ x, IsForm g f.α φ ∧ φ x ≠ 0 ∧ g.S = S := by
  let φ : AlgebraAdelesˣ → ℂ := f.φ
  obtain ⟨x, ne⟩ : ∃ x, φ x ≠ 0 := Function.ne_iff.1 f.ne_zero
  have c : Continuous φ := f.continuous
  have left (δ g) : φ (rational δ * g) = φ g := f.left δ g
  have central (z g) : φ (scalar z * g) = f.ω z * φ g := f.central z g
  have satake (v h g) : Satake (fun a => φ (g * gl (f.ι v h) a)) (f.α v) := by
    have u (g a k) (c : k ∈ RamanujanBound.Statement.maximalCompact n v) : φ (g * gl (f.ι v h) (a * k)) = φ (g * gl (f.ι v h) a) := by
      rw [map_mul, ← mul_assoc]; exact f.unramified v h (g * gl (f.ι v h) a : AlgebraAdelesˣ) k c
    refine ⟨u g, fun j a => ?_⟩
    simp only [map_mul, ← mul_assoc]
    generalize g * gl (f.ι v h) a = g
    obtain rfl | p := j.eq_zero_or_pos
    · simpa using apply_rep (J := fun a => φ (g * gl (f.ι v h) a)) (u g) (one_smul ..)
    obtain q | q := lt_or_ge n j
    · simp [RamanujanBound.Lat.down_of_lt q, RamanujanBound.heckeValue_of_lt q]
    obtain ⟨ϖ, e⟩ := RamanujanBound.Cusp.exists_uniformiser v
    exact (hecke_eq (J := fun a => φ (g * gl (f.ι v h) a)) (u g) e q).symm.trans (f.eigen v h ϖ e j p q g)
  refine ⟨⟨S, fun v h => f.ι v (mt (@l v) h), fun d => (f.integral d).mono fun v k s => ?_⟩, φ, x,
    ⟨⟨c, bounded_of_periodic (fun _ k => (k.image c.norm).bddAbove) (by simp only [left, implies_true]) (by simp [central]), left⟩,
      fun z => ⟨_, central z⟩, fun v _ => satake v _, one⟩, ne, rfl⟩
  have h := mt (@l v) s
  obtain ⟨a, l, e : emb (f.ι v h) a = adeleAt v 1 • Alg.of (Adele F) d⟩ := k h
  have := congrArg (mat (f.ι v h)) e
  rw [mat_emb, mat_smul, ev_adeleAt, one_smul] at this
  exact this ▸ l

theorem IsForm.isStandard (h : IsForm f α φ) (ne : φ x ≠ 0) : IsStandard α f.S where
  entire χ := by
    classical
    let T := f.S ∪ (eventually_cofinite.1 (eventually_charAt χ)).toFinset
    have mem {v} : v ∉ T ↔ v ∉ f.S ∧ charAt v χ ≠ 0 := by simp [T]
    have k := (h.enlarge (S := T) Finset.subset_union_left).twist fun v s => (mem.1 s).2
    refine (k.entire (mul_ne_zero ne (Circle.coe_ne_zero _))).imp fun L e => ⟨e.1, 1, fun s l => ?_⟩
    refine ((Subtype.map_injective (f := id) (p := (· ∉ T)) (fun v s => (mem.1 s).1) Function.injective_id).hasProd_iff fun v r => ?_).1 ?_
    · simp [not_not.1 fun z => r ⟨⟨v, mem.2 ⟨v.2, z⟩⟩, rfl⟩]
    · rw [e.2 s l]; exact (hasProd_euler k.norm l :)
  pair ω _ := by
    obtain ⟨C, zC, mirror⟩ := exists_mirrored
    obtain ⟨θ, same⟩ := SteinbergRankThree.Analysis.exists_charAt ω
    have good := f.S.eventually_cofinite_notMem.and <| (eventually_whole f).and <| (eventually_unit (Automorphic.Tate.different F)).and <|
      (eventually_charAt θ).and (same.and (eventually_norm_nat F zC))
    obtain ⟨N, z, bad⟩ := exists_nat_small (eventually_cofinite.1 good).toFinset fun _ => one_pos
    let T := (eventually_cofinite.1 (eventually_norm_nat F (mul_ne_zero two_ne_zero z))).toFinset
    have mem {v} : v ∉ T ↔ (pnorm v).Coprime (2 * N) := (Set.Finite.mem_toFinset _).not_left.trans norm_nat_eq_one
    choose out whole different unram same cop using fun v (s : v ∉ T) =>
      not_not.1 fun k => (bad v ((eventually_cofinite.1 good).mem_toFinset.2 k)).ne (norm_nat_eq_one.2 (mem.1 s).coprime_mul_left_right)
    have sub : f.S ⊆ T := fun v => not_imp_not.1 (out v)
    obtain ⟨δ, pos, mirror⟩ := mirror ((h.enlarge sub).twist unram) (mul_ne_zero ne (Circle.coe_ne_zero _)) ⟨fun v s => whole v s _, different⟩
    choose ε posε ram using exists_ramified θ
    have small {r : Place F → ℝ} (p : ∀ v, 0 < r v) : ∀ᶠ k in atTop, ∀ v ∈ T, ‖(((2 * N) ^ k : ℕ) : v.adicCompletion F)‖ < r v := T.eventually_all.2 fun v s => by
      simp only [Nat.cast_pow, norm_pow]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ((norm_nat_le ..).lt_of_ne ((Set.Finite.mem_toFinset _).1 s))).eventually_lt_const (p v)
    filter_upwards [eventually_gt_atTop (2 * N)] with p big prime j positive
    obtain ⟨k, large, a, b⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (r := 2 * N) (by omega)).eventually_gt_atTop ((p ^ j) ^ 2)).and
      ((small fun _ => pos).and (small posε))).exists
    have q := one_lt_pow₀ prime.one_lt positive.ne'
    have cQ (v) (s : v ∉ T) := (mem.1 s).pow_right k
    generalize (2 * N) ^ k = Q at large a b cQ
    have cP (v s) := (norm_nat_eq_one.1 (cop v s)).mul_right (cQ v s)
    have zP := mul_ne_zero zC large.ne_bot
    obtain ⟨η, χ, u, deep⟩ := exists_deep F zP
    obtain ⟨η', χ', u', far, shallow⟩ := exists_shallow F q large
    obtain ⟨ψ, prim, e⟩ := SteinbergRankThree.Analysis.exists_primitive (χ * θ)
    obtain ⟨ψ', prim', e'⟩ := SteinbergRankThree.Analysis.exists_primitive (χ' * (χ * θ))
    have val {v} (s) := charAt_mul (u.ne_zero (cP v s)) (unram v s)
    have val' {v} (s) := charAt_mul (u'.ne_zero (cQ v s)) ((val s).trans_ne (mul_ne_zero (u.ne_zero (cP v s)) (unram v s)))
    refine ⟨ψ, ψ', prim, prim', ?_, ?_⟩
    · have o {y} (i : y ∈ GaussianFoundations.HeckeCharacters₂.powers F (p ^ j)) : y.1 ∉ T := mem.2 <| (Nat.coprime_pow_left_iff y.2.pos ..).1 <|
        (congrArg (Nat.Coprime · _) (GaussianFoundations.HeckeCharacters₂.mem_powers.1 i)).mpr ((Nat.coprime_of_lt_prime (by omega) big prime).pow_left j)
      obtain empty | ⟨y, i⟩ := (GaussianFoundations.HeckeCharacters₂.powers F (p ^ j)).eq_empty_or_nonempty
      · exact ⟨1, one_ne_zero, by simp [empty]⟩
      refine ⟨η (p ^ j) * (1 - η' (p ^ j)), mul_ne_zero (u.ne (GaussianFoundations.HeckeCharacters₂.mem_powers.1 i ▸ (cP _ (o i)).pow_left _)) (sub_ne_zero.2 far.symm), fun y i => ?_⟩
      rw [values, values, values, ← e, ← e', val' (o i), val (o i), u.eq (cP _ (o i)), u'.eq (cQ _ (o i)), same _ (o i), ← GaussianFoundations.HeckeCharacters₂.mem_powers.1 i,
        GaussianFoundations.HeckeCharacters₂.size, map_pow, map_pow]
      ring
    convert mirror Q ((one_lt_pow₀ q two_ne_zero).trans large) a cP χ χ' (fun v s => u.ne_zero (cP v s)) (fun v s => u'.ne_zero (cQ v s)) deep shallow using 2 with y
    simp only [Pi.sub_apply, traces, values, ← e, ← e']
    by_cases s : y.1 ∈ T
    · have r (χ') := ram y.1 _ Q zP (dvd_mul_left ..) (b _ s) χ χ' deep
      simp [s, r χ' shallow, show charAt y.1 (χ * θ) = 0 by simpa using r 1 fun _ _ _ => rfl]
    · simp only [s, out _ s, val' s, val s, ite_false, mul_pow, ← Finset.mul_sum]; ring

end

instance : HasStandard where
  out {n F D} _ _ _ _ f S a _ l one := a.induction (P := fun n F _ _ D _ _ => ∀ (f : Statement.Eigenform n F D) S, f.S ⊆ S → (∀ v ∉ S, ∀ i, ‖f.α v i‖ = 1) → IsStandard f.α S)
    (fun f _ l one => have ⟨_, _, _, h, ne, e⟩ := exists_isForm f l one; e ▸ h.isStandard ne) f S l one

end SteinbergForms.Analysis.Standard
