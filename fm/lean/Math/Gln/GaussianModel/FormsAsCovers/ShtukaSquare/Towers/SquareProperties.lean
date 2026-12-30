import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SquareTower
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.FactorSections
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SquareOfCube
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Lemmas
import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Countable

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology
open QuaternionForms hiding red ulim
open scoped Pointwise
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))}

theorem Ground.exists_generates (𝓔 : Ground L n) (𝓖 : Setting L n) : ∃ A : Set (Op (Sht (matrices L) n)), A.Countable ∧ Powers.Generates (Op 𝓔.k.lin) A :=
  let ⟨_, c, h⟩ := (𝓔.fibre 𝓖).exists_generates (fun _ => Powers.hasGenerators_shtuka n) (top_unique (le_sup_of_le_right (le_iSup_of_le () fun _ _ X _ => SitedFieldEmbedding.range_self (.id _) X)))
  ⟨_, Set.countable_iUnion fun j => (c j).image _, h⟩

theorem HodgeModel.mul_mem {𝓔 : Ground L n} (M : HodgeModel 𝓔 𝓖 𝔾 V stable A) {a b : ℚ} {c c'} (p : 0 ≤ a) (q : 0 ≤ b) (m : c ∈ M.X.tower.scalars fun _ => a)
    (m' : c' ∈ M.X.tower.scalars fun _ => b) : ∃ v : {v : V // v.1 ∈ thetas n}, M.x ((a + b) • v.1) = c * c' := by
  obtain ⟨u, i, rfl⟩ := (M.scalars p).le m
  obtain ⟨w, j, rfl⟩ := (M.scalars q).le m'
  obtain ⟨v, k, e⟩ := ((convex_thetas.linear_preimage V.subtype).add_smul p q).ge (Set.add_mem_add i j)
  exact ⟨⟨v, k⟩, (congrArg _ e).trans (M.x.map_add_eq_mul u w)⟩

variable [NeZero (2 * frank n - 2)]
theorem HodgeModel.isRatio {𝓔 : Ground L n} (M : HodgeModel 𝓔 𝓖 𝔾 V stable A) (gen : Powers.Generates (Op 𝓔.k.lin) A) (a : Op (Sht (matrices L) n)) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, M.X.tower.IsRatio (fun _ => (T : ℚ)) ε (emb _ M.X.F a) :=
  Tower.isRatio_of_generates gen _ M.adjoins.tower (fun _ m _ p => (M.ratio m p).imp fun _ => And.right) a p

namespace HodgeSquare
variable {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} (S : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)

theorem mem_sec₁ {s t} (m : s ∈ M.X.tower.𝒜 fun _ => t) : s ∈ (S.square mem).sec₁ t := by
  have ⟨a, b⟩ := S.isSquare.map_mem m
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  exact ⟨⟨a, S.mem_poly.2 ⟨_, fun i => S.y_mem (s i), (UltraPower.map_mk ..).symm⟩⟩, b, S.mem_poly.2 ⟨_, fun i => S.x_mem (s i), (UltraPower.map_mk ..).symm⟩⟩

omit [NeZero (2 * frank n - 2)] in
theorem fixed_eq (a) : S.pair.fixed a = emb _ M.X.F a := by change ofOp M.X.F (OpHom.ofFEmb (incl M) a) = _; simp [incl]

theorem hasRatios (gen : Powers.Generates (Op (ground 𝓖).k.lin) A) : (S.square mem).HasRatios := fun a ε p => by
  obtain ⟨T, s, i, q, j, u, l⟩ := (M.isRatio gen a p).exists
  rw [← S.fixed_eq] at l
  exact ⟨(T : ℚ), by positivity, s, S.mem_sec₁ mem i, q, S.mem_sec₁ mem j, u, l⟩

theorem hasSwaps : (S.square mem).HasSwaps := fun g Z =>
  have m (c) : emb (UltraPower (Op (ground 𝓖).k.lin) late) (UltraPower S.F late) c ∈ S.tower.𝒜 (deg 0) ⊓ S.pair.poly.toAddSubgroup := by rw [map_zero]; exact S.const_mem c
  let ⟨c, e⟩ := S.exists_swap g Z
  ⟨_, m c.1, _, m c⁻¹.1, map_mul_eq_one (emb _ (UltraPower S.F late)) c.mul_inv, e⟩

theorem hasCube : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (x : AddChar E S.F) (ψ : _) (v : _), Long.HasCube S.tower x ψ v :=
  let ⟨E, _, _, _, _, _, h⟩ := M.toric
  let ⟨_, _, k⟩ := h.exists_cube (mul_one _).symm
  let ⟨x, ψ, k⟩ := S.isSquare.exists_cube k
  ⟨E × E, _, _, x, ψ, _, k⟩

set_option maxHeartbeats 800000 in
theorem hasScalars : (S.square mem).HasScalars := fun D z a p b q => by
  have pos : Pos (deg (a, b)) := Fin.forall_fin_two.2 ⟨p, q⟩
  obtain ⟨e, e0, l⟩ := exists_below (isOpen_pos.eventually_mem pos)
  let Z : Submodule (Values (Op (ground 𝓖).k.lin))ᵐᵒᵖ S.tower.AmbientFunctions :=
    ⨆ s ∈ {s | s ∈ S.tower.𝒜 (deg D) ⊓ S.pair.poly.toAddSubgroup ∧ ∀ f, Commute s f}, S.tower.im s (deg (a, b))
  obtain ⟨W, zero, all⟩ : ∃ W, Rk W Z = 0 ∧ ∀ Y, Rk Y Z = 0 → Y ≤ W := ⟨⨆ (Y) (_ : Rk Y Z = 0), Y, Rk.iSup_eq_zero.2 fun _ => Rk.iSup_eq_zero.2 id, fun Y h => le_iSup₂_of_le Y h le_rfl⟩
  have down {Y} (h : Rk Y W = 0) : Rk Y Z = 0 := nonpos_iff_eq_zero.1 ((Rk.triangle Y W Z).trans (by rw [h, zero, add_zero]))
  refine down <| Rk.eq_zero (S.tower.le_of_products (t := deg (D + (a, b))) (Z := W) (e := e) (fun j => Rat.cast_pos.1 (e0 j)) (fun j => ?_) (by intro _ h; exact all _ (down h)) ?_)
  · rw [map_add, add_sub_assoc]; exact add_pos_of_nonneg_of_pos ((Fin.forall_fin_two (p := fun j => 0 ≤ deg D j)).2 z j) (l j)
  rintro _ - - ⟨r, s, _, ⟨c, i, c', j, rfl⟩, r0, lt, m, rfl⟩
  have : ∀ᶠ k in late, ∃ v : {v : V // v.1 ∈ thetas n} × {v : V // v.1 ∈ thetas n}, letI t := approx (deg (D + (a, b)) - real e) k
      s k * (S.y c * S.x c') = S.y (M.x (t 0 • v.1.1)) * S.x (M.x (t 1 • v.2.1)) := by
    filter_upwards [m, approx_pos lt] with k ⟨u, f, u', g, eq⟩ z
    obtain ⟨v, x⟩ := M.mul_mem (z 0).le (r0 0).le f i
    obtain ⟨w, y⟩ := M.mul_mem (z 1).le (r0 1).le g j
    refine ⟨(v, w), ?_⟩
    rw [show deg (D + (a, b)) - real e = deg (D + (a, b)) - real r + real (r - e) by ext; simp [real]]
    simp only [approx_add, approx_rat, Pi.add_apply (approx _ _), x, y, ← eq, map_mul]
    exact (((M.X.tower.scalar g).map S.x).commute _).mul_mul_mul_comm ..
  obtain ⟨v, eq⟩ := this.choice
  let T (t : Fin 2 → ℝ) : UltraPower S.F late := S.pair.fst (theta M (v · |>.1.1) (t 0)) * S.pair.snd (theta M (v · |>.2.1) (t 1))
  have scalar (γ t) : IsScalar (theta M γ t) := isScalar_mk (.of_forall fun _ => M.scalar _)
  have split : UltraPower.mk late s * .mk late (fun _ => S.y c * S.x c') = T (deg D) * T (deg (a, b) - real e) := by
    simp only [T]; rw [(((scalar _ _).map S.pair.snd).commute _).mul_mul_mul_comm]
    simp only [← map_mul, ← AddChar.map_add_eq_mul]
    simp only [theta, AddChar.coe_mk, UltraPower.map_mk]
    rw [map_add, add_sub_assoc] at eq
    exact (mk_congr eq).trans (map_mul ..)
  rintro _ ⟨ξ, k, rfl⟩
  refine all Z (Rk.eq_zero le_rfl) <| (le_iSup₂_of_le (T (deg D)) ⟨S.theta_mem (v · |>.1.2) (v · |>.2.2) z.1 z.2, (((scalar _ _).map _).mul ((scalar _ _).map _)).commute⟩ le_rfl : S.tower.im _ _ ≤ Z)
    ⟨T (deg (a, b) - real e) • ξ, ?_, (mul_smul ..).symm.trans (congrArg (· • ξ) split.symm)⟩
  have := (S.theta_mem (v · |>.1.2) (v · |>.2.2) (l 0).le (l 1).le).1 _ _ k
  rwa [show deg ((deg (a, b) - real e) 0, (deg (a, b) - real e) 1) + real e = deg (a, b) by ext j; fin_cases j <;> simp [deg]] at this

end HodgeSquare

theorem exists_square {𝔾 : Subgroup (GL (Fin n) 𝔸)} [Countable 𝔾] (le : 𝔾 ≤ special n) {T : Set (Grand.Test (Fin n) ℝ)} (count : T.Countable) :
    ∃ (𝓖 : Setting L n) (V : Submodule ℚ (Grand.Test (Fin n) ℝ)) (stable : _) (A : _) (M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A) (S : HodgeSquare M), T ⊆ V ∧
      Powers.Generates (Op (ground 𝓖).k.lin) A ∧ ∀ (φ : ℕ → V) (m : ∀ i, (φ i).1 ∈ thetas n), (S.square m).HasRatios ∧ (S.square m).HasSwaps ∧ (S.square m).HasScalars := by
  have two : 2 ≤ frank n := by have := NeZero.pos (2 * frank n - 2); omega
  have lin := le.trans special_le
  obtain ⟨𝓖, suits, -⟩ := exists_suits (L := L) two lin ∅ Set.countable_empty
  obtain ⟨A, c, gen⟩ := (ground 𝓖).exists_generates 𝓖
  obtain ⟨V, stable, sub, ⟨M⟩⟩ := exists_hodgeModel two (ground 𝓖) lin (fun g m => absDet_special g (le m)) (fun g m => fixes_special g (le m)) suits count c
  obtain ⟨S⟩ := nonempty_hodgeSquare M le
  exact ⟨𝓖, V, stable, A, M, S, sub, gen, fun _ m => ⟨S.hasRatios m gen, S.hasSwaps m, S.hasScalars m⟩⟩

end FormsAsCovers.Blur.True
