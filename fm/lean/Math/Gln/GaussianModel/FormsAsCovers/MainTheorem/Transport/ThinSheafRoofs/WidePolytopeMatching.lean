import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.NarrowPolytopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.CompanionConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.MatchedPairLimit

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Grand Grand.Variety Filter
open Grand.Limit (Divisors IsConvex)
open Model.Over (mul)
open Model (Matrices reach)
open scoped Pointwise

variable {P : Type} [Divisors P] {d n e ρ I C J k ℓ t ports : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {h f Z r ν : Deg H} {N : Deg H → ℕ}
  {R : Matrices Y.all Y.C N} {w w' c θ q ε η m ω : ℝ}

structure IsSlight (M : Y.Mod H) (r ν : Deg H) (m ω : ℝ) : Prop where
  size {a} : Dom (Y.all.rich H) r a → Model.dim M a ≤ m
  thin {a b g s} : Dom (Y.all.rich H) r a → g ∈ (Y.all.rich H).nef ∧ ν - g ∈ (Y.all.rich H).nef → a + g = b → s ∈ Y.all.sec g → IsUnit s → Model.Over.loss M a b s ≤ ω

structure Keeps (c : ℝ) (M : Y.Mod H) (M' : Y'.Mod H) : Prop extends Inherits c M M' where
  reach {a b : Deg H} : a.1 ≤ b.1 → reach M' a b 1 = reach M a b 1

theorem reach_ultra {ι} {𝒰 : Ultrafilter ι} {M : Y.Mod H} {M' : Y'.Mod H} (L : Ultra n 𝒰 M M') {a b : Deg H} (l : a.1 ≤ b.1) : reach M' a b 1 = reach M a b 1 := by
  have e {K : Type} [OpField K] {A B : ModuleCat.{0} Kᵐᵒᵖ} (u : A ⟶ B) : mapRank (fun _ _ : Unit => u) = Rate.Seed.dim u.hom.range ⊥ := by
    refine Eq.trans (b := Rate.Seed.dim (u.hom.range.map (.pi fun _ : Unit => .id)) ⊥) (congrArg (Rate.Seed.dim · ⊥) ?_) ?_
    · rw [← LinearMap.range_comp]; exact Eq.trans (congrArg _ (by simp; rfl)) ((LinearEquiv.funUnique Unit Kᵐᵒᵖ A).range_comp _)
    · rw [Rate.Seed.dim_map]; congr 1; ext; simp [funext_iff]
  have := tendsto_nhds_unique (L.rank fun _ (_ _ : Unit) => mul M a b (scalar Y (0 : X.E n))) tendsto_const_nhds
  rwa [L.scalar (by simpa), e, e, ← scalar, scalar_zero, scalar_zero] at this

structure Choices (ρ I C ports ℓ : ℕ) (ε η θ : ℝ) : Prop where
  two : 2 ≤ ports
  pos : 0 < η
  small : η ≤ 1 / 4
  le : 2 * ε ≤ η ∧ 2 * θ ≤ ε * η
  wide : 10 ≤ θ * C
  many : ∃ t : ℕ, 4 * I < 2 ^ t ∧ (((ρ + 1) * t + 1) ^ 2 : ℝ) ≤ η ^ 3 * ℓ

variable (off : ∀ a b s i j, Lies roomᶜ (R.act a b s i j)) (m0 : 0 < m)
include off m0

set_option maxHeartbeats 1000000 in
theorem exists_pairs (ch : Choices ρ I C ports ℓ ε η θ) (a : Deg H) (deg : Idx →+ Deg H) (pos : ∀ q, 0 ≤ (deg q).1) (convex : IsConvex (deg (0, 4, J)).1)
    (odd : ∀ q ≤ (4 * I, C + 4, C * J + J), IsOdd R (a + deg q)) (size : ∀ q ≤ (4 * I, C + 4, C * J + J), Model.dim R.module (a + deg q) ≤ m)
    (thin : ∀ q δ, q + δ ≤ (4 * I, C + 4, C * J + J) → δ.1 = 0 → ∀ s ∈ Y.all.sec (deg δ), IsUnit s → Model.Over.loss R.module (a + deg q) (a + deg (q + δ)) s ≤ θ * m)
    {D} {φ : X.E n} {ψ : Fin ρ → X.E n} (hD : D ≤ (deg (0, 1, 0)).1) (hφ : ∀ x, X.val n x φ ≤ (deg (0, 0, 1)).1 x)
    (hψ : ∀ (a : Fin ρ → ℕ) x, X.val n x (∑ v, a v • ψ v) ≤ (deg (∑ v, a v, 0, 0)).1 x) {B : Set Y.Ring} (good : IsMatched D φ ports J ℓ ε η B) :
    ∃ i ≤ I, ∃ i' ∈ Finset.Icc (3 * I) (4 * I), ∃ p : Pairs R.module (a + deg ((0, C, C * J) + (i, 0, 0))) ports, p.Fills (340 * η * m) ∧
      defect (p.span (scalar Y φ) J (combs B * scalar Y '' monomials ψ (i' - i)) (a + deg ((0, C, C * J) + (i', 1, J)))) ≤ 340 * η * m := by
  obtain ⟨S, N, eq, sec, sub, rfl, four⟩ := good
  obtain ⟨t, lt, many⟩ := ch.many
  have θ0 : 0 ≤ θ := (pos_of_mul_pos_left (lt_of_lt_of_le (by simp) ch.wide) C.cast_nonneg).le
  have lies (φ) : Lies ∅ ((Y.variety n).unit φ) := .of_fixed fun g => (map_smul (UltraPower.diag late) g _).symm.trans (congrArg _ ((Y.variety n).smul_x g φ))
  have fits : (family a off deg pos odd).Fits S (UltraPower.diag late) fun a => (Y.variety n).unit (∑ v, a v • ψ v) :=
    { sec k s m := Y.sec_le ((nsmul_le_nsmul_right hD k).trans_eq (by rw [← Submodule.coe_smul_of_tower, ← map_nsmul]; simp)) (sec k s m)
      mem := eq ▸ scalar_mem Y hφ
      lies := eq ▸ lies φ
      const q c := by dsimp only; split_ifs with l; exacts [(odd q l).1 fun _ => c, (smul_zero _).symm]
      zero := by simpa using! congrFun (scalar_zero (n := n) Y) 0
      add a b := by simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using! congrFun (scalar_add (n := n) Y) 0
      mem_z a := scalar_mem Y (hψ a)
      lies_z _ := lies _ }
  obtain ⟨i, li, i', li', ⟨L⟩⟩ := exists_level (B₀ := room) fits (fun c => Grand.Transport.odd_large (Set.countable_of_injective_of_countable_image GaussianFoundations.TestsBoundedBy.odd.injective.injOn c))
    (fun _ m => ⟨Set.image_subset_range _ _ m, (·.2 m)⟩) four sub ch.two (isThin_family off deg pos odd convex size thin) m0 θ0 ch.pos ch.small ch.le.1 ch.le.2 (by
      have C1 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun e => by have := ch.wide; norm_num [e] at this)
      have := mul_le_mul_of_nonneg_right (ch.wide.trans (le_add_of_nonneg_right θ0)) (show (0 : ℝ) ≤ C * J + 1 by positivity)
      push_cast; nlinarith [J.cast_nonneg (α := ℝ)]) lt many
  have le := Finset.mem_Icc.1 li'
  have pow l (k : l ≤ J) : scalar Y φ ^ l ∈ Y.all.sec (deg (0, 0, J)) := by
    simpa [k, eq] using! (family a off deg pos odd).mul_mem (Family.pow_mem fits.mem l) ((family a off deg pos odd).one_mem (0, 0, J - l))
  have sum {u : Fin ρ → ℕ} (e : i + ∑ v, u v = i') : deg ((0, C, C * J) + (i', 1, J)) = deg ((0, C, C * J) + (i, 0, 0)) + deg (0, 1, 0) + deg (0, 0, J) + deg (∑ v, u v, 0, 0) := by
    simp only [← map_add]; simp [e]
  obtain ⟨p, fills, graph⟩ := pairs_of_level off deg pos odd L (by simp; omega) (by simp; omega)
    (S := {t | ∃ s ∈ N, ∃ (c : _) (u : Fin ρ → ℕ), i + ∑ v, u v = i' ∧ (fun _ => s) * Y.const c * scalar Y (∑ v, u v • ψ v) = t})
    (fun s m l k u e => eq ▸ sec_mul (sec_mul (Y := Y) (fits.sec 1 (sub m)) (pow l k) rfl) (scalar_mem Y (hψ u)) (by rw [sum (u := u) (by simpa using e)]; abel)) (by
      rintro _ ⟨s, m, c, u, e, rfl⟩
      refine ⟨s, m, c, u, by simpa using e, fun l => ?_⟩
      rw [eq]; change _ * scalar Y φ ^ l = (fun _ => s) * scalar Y φ ^ l * scalar Y _ * _
      simp only [mul_assoc]; rw [((commute_scalar Y φ _).pow_left l).eq, (commute_scalar Y _ (Y.const c)).eq, mul_assoc])
  rw [eq] at graph
  refine ⟨i, li, i', li', p, fills, le_trans (defect_mono (Pairs.span_closure pow ?_ ?_)) graph⟩
  · rintro _ ⟨s, m, c, u, e, rfl⟩
    exact sec_mul (sec_mul (Y := Y) (b := 0) (fits.sec 1 (sub m)) (Y.const_mem_sec c) rfl) (scalar_mem Y (hψ u)) (by rw [sum e]; abel)
  rintro _ ⟨s, m, _, ⟨_, ⟨u, e, rfl⟩, rfl⟩, rfl⟩
  refine (AddSubgroup.closure_le ((AddSubgroup.closure _).comap (.mulRight _))).2 ?_ m
  rintro _ ⟨_, ⟨s, m, rfl⟩, c, rfl⟩
  exact AddSubgroup.subset_closure ⟨s, m, c, u, by rw [e.out]; omega, rfl⟩

set_option maxHeartbeats 2000000 in
theorem exists_far (p : Polar X n e w h f Z) (nef : h ∈ (Y.all.rich H).nef) (z : Dom (Y.all.rich H) ((20 : ℝ)⁻¹ • h + f) Z) (big : X.IsBig H) {good}
    (lim : HasLimits X n c good) (ch : Choices e ((e * d + 2) * I) C ports ℓ ε η θ) (I0 : 0 < I)
    (moves : ∀ A, IsCompanion X n A → good A → ∀ Q, FormsAsCovers.Sheaf.Ring.Absorbs A.variety (poly p (I : ℚ)⁻¹ - Q) →
      OnMoves (Y := Y) A Q (poly p (I : ℚ)⁻¹) (IsMatched (poly p (I : ℚ)⁻¹ ∘ X.val n) (k • p.φ) ports J ℓ ε η))
    (w1 : w' ≤ 1) (wI : 2 * ((C + 4) * (I : ℝ)⁻¹) ≤ w') (wq : 1 + 12 * (C + 4) + (C * J + J) * k ≤ w' * q) (thick : Model.Over.AreUniformlyThick tripleUltrafilter.toFilter fun _ => R.module)
    (odd : ∀ a, Dom (Y.all.rich H) ((50 : ℝ) • (h + q • f)) a → IsOdd R a) (slight : IsSlight R.module ((50 : ℝ) • (h + q • f)) (w' • (h + q • f)) m (θ * m)) :
    ∃ (Y' : X.Over) (M : Y'.Mod H) (_ : ∀ a, IsLat Y'.C (M.obj a)), Keeps c R.module M ∧ ∃ t T v : ℝ, (0 ≤ t ∧ t ≤ 1 ∧ 2 + t ≤ T ∧ T ≤ 5 ∧ 0 ≤ v ∧ 8 * v ≤ w') ∧
      ∃ s : Pairs M (-t • p.h₀ + -((J * k) • f)) ports, s.Fills (341 * η * m) ∧
        defect (s.span (scalar Y' (k • p.φ)) J (Y'.all.sec (12 • f.1 + T • p.Q)) ((T - t + v) • p.h₀ + 12 • f)) ≤ 340 * η * m := by
  obtain ⟨u, u0, eu⟩ : ∃ u : ℚ, 0 < u ∧ (I : ℚ)⁻¹ = (e * d + 2) * u := ⟨(I : ℚ)⁻¹ / (e * d + 2), by positivity, by field_simp⟩
  have eu' : (I : ℝ)⁻¹ = (e * d + 2) * u := by simpa using congrArg (Rat.cast (K := ℝ)) eu
  have one : ((e * d + 2) * I : ℕ) * (u : ℝ) = 1 := by push_cast; rw [mul_right_comm, ← eu']; field_simp
  have f0 := fibre_nonneg p
  have h0 := above_nonneg p
  obtain ⟨ψ, hψ, wide⟩ := exists_digits p u0.le
  obtain ⟨deg, eq⟩ : ∃ deg : Idx →+ Deg H, ∀ x, deg x = (x.1 * u + x.2.1 * (I : ℝ)⁻¹) • p.h₀ + (12 * x.2.1 + x.2.2 * k : ℝ) • f :=
    ⟨.mk' (fun x => (x.1 * u + x.2.1 * (I : ℝ)⁻¹) • p.h₀ + (12 * x.2.1 + x.2.2 * k : ℝ) • f) fun _ _ => by simp only [Prod.fst_add, Prod.snd_add]; module, fun _ => rfl⟩
  obtain ⟨a, ea⟩ : ∃ a : Deg H, a = -(1 + C * (I : ℝ)⁻¹) • p.h₀ - (12 * C + (C * J + J) * k : ℝ) • f := ⟨_, rfl⟩
  have bounds {x : Idx} (l : x ≤ (4 * ((e * d + 2) * I), C + 4, C * J + J)) : (0 ≤ x.1 * (u : ℝ) ∧ x.1 * (u : ℝ) ≤ 4) ∧ (0 ≤ x.2.1 * (I : ℝ)⁻¹ ∧ 2 * (x.2.1 * (I : ℝ)⁻¹) ≤ w') ∧
      (0 : ℝ) ≤ 12 * x.2.1 + x.2.2 * k ∧ 1 + 12 * x.2.1 + x.2.2 * k ≤ w' * q := by
    obtain ⟨a, b, c⟩ := l
    exact ⟨⟨by positivity, by grw [a, Nat.cast_mul, mul_assoc, one]; simp⟩, ⟨by positivity, by grw [b]; simpa using wI⟩, by positivity, by grw [b, c]; simpa using wq⟩
  obtain ⟨-, ⟨c₁, c₂⟩, c₃, c₄⟩ := bounds (x := (0, C, C * J + J)) (by simp)
  push_cast at c₁ c₂ c₃ c₄
  have qq : w' * q ≤ q := mul_le_of_le_one_left (pos_of_mul_pos_right (a := w') (by linarith) (by linarith)).le w1
  have range {x} (l : x ≤ _) : Dom (Y.all.rich H) ((50 : ℝ) • (h + q • f)) (a + deg x) := let ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := bounds (x := x) l
    dom p Y nef z (by linarith) 0 (x.1 * u + x.2.1 * (I : ℝ)⁻¹ - 1 - C * (I : ℝ)⁻¹) 0 (12 * x.2.1 + x.2.2 * k - 12 * C - (C * J + J) * k) (by rw [ea, eq]; module) (by and_intros <;> linarith)
  obtain ⟨t, t0, low⟩ := p.big
  have up (x : ℚ) : poly p x + (u * t : ℝ) • (X.chart n).H ≤ poly p (x + u) := by
    grw [mul_smul, show t • (X.chart n).H ≤ hull p from low]; exact le_of_eq (by simp only [poly]; module)
  have up' := up (e * d * u + u)
  rw [show e * d * u + u + u = (I : ℚ)⁻¹ by linarith] at up'
  obtain ⟨Y', M, ι, 𝒰, L, B, inh, often, spans⟩ := lim big (length_obj_ne_top_of_isLat _) thick (isPolytope_poly p (by positivity)) (isPolytope_poly p (by simp))
    (add_nonneg (smul_nonneg (by positivity) (hull_nonneg p)) (nsmul_nonneg (Toric.seg_nonneg _) _)) _ (by positivity) (up (e * d * u)) up' _
    fun A c g => moves A c g _ (absorbs_of A ⟨u * t, by positivity, le_sub_iff_add_le'.2 up'⟩)
  have hφ x : X.val n x (k • p.φ) ≤ k * f.1 x := by rw [map_nsmul, nsmul_eq_mul, p.fibre]; gcongr; simp
  have hD : poly p (I : ℚ)⁻¹ ∘ X.val n ≤ (deg (0, 1, 0)).1 := by grw [poly_comp, p.le, eq]; exact fun x => by simp [add_comm]
  replace often := often.mono fun _ => exists_pairs off m0 ch a deg (fun x => by rw [eq]; exact add_nonneg (smul_nonneg (by positivity) h0) (smul_nonneg (by positivity) f0))
    (by rw [eq]; exact Divisors.add_mem (Divisors.smul_mem (by positivity) p.convex) (Divisors.smul_mem (by positivity) (fibre_convex p))) (fun _ l => odd _ (range l))
    (fun _ l => slight.size (range l)) (fun x δ l e s => let ⟨_, ⟨_, _⟩, _, _⟩ := bounds (le_add_self.trans l)
      slight.thin (range (le_self_add.trans l)) (narrow p Y nef 0 (δ.2.1 * (I : ℝ)⁻¹) (12 * δ.2.1 + δ.2.2 * k) (by rw [eq, e]; module) (by and_intros <;> linarith))
        (by rw [map_add, add_assoc])) (ψ := ψ) hD (by simpa [eq] using hφ) (by simpa [eq, mul_assoc] using hψ)
  obtain ⟨i, li, often⟩ := (𝒰.eventually_exists_mem_iff (Set.finite_Iic _)).1 often
  obtain ⟨i', li', often⟩ := (𝒰.eventually_exists_mem_iff (Finset.finite_toSet _)).1 often
  simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_Iic] at li li'
  obtain ⟨j, rfl⟩ := exists_add_of_le (by omega : i ≤ i')
  rw [Nat.add_sub_cancel_left] at often
  have := inh.space
  have main := exists_limit (b' := a + deg ((0, C, C * J) + (i + j, 1, J)) - deg (0, 1, 0)) L spans
    (Y'.sec_le fun x => add_le_add (mul_le_mul_of_nonneg_right (Rat.cast_le.2 (by linarith)) (hull_nonneg p _)) le_rfl) (by rwa [sub_sub_cancel]) (inh.dim _) (finite_monomials ψ j) (by
      rintro _ ⟨b, rfl, rfl⟩ l le x
      have := f0 x
      grw [map_add, map_nsmul _ l, hψ, hφ, nsmul_eq_mul, le]
      exacts [le_of_eq (by simp [eq]; ring), mul_nonneg k.cast_nonneg this]) (mul_pos ch.pos m0) often
  rw [show a + deg ((0, C, C * J) + (i, 0, 0)) = -(1 - i * u : ℝ) • p.h₀ + -((J * k) • f) by rw [ea, eq]; simp only [Prod.mk_add_mk]; module,
    show a + deg ((0, C, C * J) + (i + j, 1, J)) = ((e * d + j) * u - (1 - i * u) + 2 * u : ℝ) • p.h₀ + 12 • f by rw [ea, eq, eu']; simp only [Prod.mk_add_mk]; module] at main
  obtain ⟨s, fills, graph⟩ := main
  have scale {x y : ℕ} (l : x ≤ y) : (x * u : ℝ) ≤ y * u := by gcongr
  have pow l (le : l ≤ J) : scalar Y' (k • p.φ) ^ l ∈ Y'.all.sec ↑((J * k) • f) := scalar_nsmul Y' l ▸ scalar_mem Y' fun x => by
    grw [map_nsmul _ l, hφ, nsmul_eq_mul, le]; exacts [by simp [mul_assoc], mul_nonneg k.cast_nonneg (f0 x)]
  refine ⟨Y', M, this, ⟨inh, reach_ultra L⟩, _, _, _, ?_, s, by convert fills using 1; ring, le_trans (defect_mono (Pairs.span_closure pow ?_ ?_)) graph⟩
  · have a := scale li; have b := scale li'.1; have c := scale li'.2; have := scale i.zero_le; have x := scale (e * d).zero_le
    push_cast at a b c this x one; and_intros <;> linarith [(Rat.cast_pos (K := ℝ)).2 u0]
  · rintro _ ⟨s, m, _, ⟨_, ⟨b, rfl, rfl⟩, rfl⟩, rfl⟩
    refine Y'.sec_le ?_ (Y'.all.mul m (scalar_mem Y' (hψ b)))
    grw [poly_comp, p.le]; exact fun x => by simp; linarith [mul_nonneg ((Rat.cast_pos (K := ℝ)).2 u0).le (h0 x)]
  · simpa only [poly_comp, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast] using! wide Y' j

end FormsAsCovers.Summit.Transport.Seeds
