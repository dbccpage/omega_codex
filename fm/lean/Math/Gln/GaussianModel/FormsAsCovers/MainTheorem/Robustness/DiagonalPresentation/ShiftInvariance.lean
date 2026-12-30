import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.LongShifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.MovingRows

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar Tower termwise_const)
open scoped FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
set_option quotPrecheck false in
local notation "𝕂" => Op (ground 𝓖).k.lin
local notation "𝔽" => Op (Sht (matrices L) n)
set_option maxHeartbeats 800000

variable {U : Set (Label n)} {θ η ε : ℝ} {P : Type} [Fintype P] {v : P → V}

variable (M) in
def cst : 𝕂 →ₒ M.X.Lim := (UltraPower.diag late).comp (Variety.emb 𝕂 M.X.F)

variable (M) in
def bare : Subring M.X.Lim := ((UltraPower.diag late).comp (Variety.emb 𝔽 M.X.F)).toRingHom.range

omit [NeZero (2 * frank n - 2)] in
theorem fam_eq (a : 𝔽) : Q.pair.fam a = UltraPower.diag late (Variety.emb 𝔽 M.X.F a) := congrArg (UltraPower.diag late) (Q.fixed_eq a)

section
omit [NeZero (2 * frank n - 2)]

theorem cst_const (c) : cst M c ∈ consts M.X.Lim := ⟨UltraPower.diag late c, Variety.emb_mk _⟩

theorem cst_bare (c) : cst M c ∈ bare M := ⟨Variety.emb 𝕂 𝔽 c, congrArg (UltraPower.diag late) (M.adjoins.tower c)⟩

theorem move_bare (J) {s} : s ∈ bare M → move J s ∈ bare M := by rintro ⟨a, rfl⟩; exact ⟨move J a, map_move J _ (map_smul ((UltraPower.diag late).comp (Variety.emb 𝔽 M.X.F))) a⟩

theorem isUnit_sub {a b : V} (ne : a ≠ b) : IsUnit (M.x a - M.x b) := by
  classical
  obtain ⟨s, e⟩ := Laurent.exists_scalar (x := M.x a - M.x b) fun g => by rw [smul_sub, (M.scalar a).2, (M.scalar b).2]
  refine e ▸ (IsUnit.mk0 s fun z => ?_).map _
  rw [z, map_zero, eq_comm, sub_eq_zero] at e
  have one : Rk (Submodule.span 𝔽ᵐᵒᵖ {M.x b}) (Variety.ideal 𝔽 0) ≤ 1 := Rk_span_le ..
  have := M.adjoins.free {a, b} (fun _ => 1) 0
  simp only [Finset.coe_pair, Set.image_pair, e, map_one, mul_one, Set.pair_eq_singleton, norm_zero, ENNReal.ofReal_zero, mul_zero, add_zero] at this
  simpa [ne] using this.trans one

end

theorem exists_power (gen : Q.IsGenerated) (k : ℕ) : ∃ φ : (𝕊).R →ₒ (𝕊).R, (∀ s, φ ((𝕊).snd s) = (𝕊).snd s) ∧ (∀ s ∈ bare M, φ ((𝕊).fst s) = (𝕊).fst s) ∧
    (∀ v, φ ((𝕊).fst (Diagonal.mono M v)) = (𝕊).fst (Diagonal.mono M (k • v + v))) ∧ ∀ {U θ η f}, (𝕊).Nearly U θ η f → (𝕊).Nearly U θ η (φ f) := by
  obtain ⟨_, _, w, cone, hy, hx⟩ := gen
  let f := DistribSMul.toAddMonoidHom V (k + 1 : ℚ)
  have inj : Function.Injective f := smul_right_injective _ (by positivity)
  obtain ⟨ψ, a, b⟩ := M.cone.extend (.id _) (.id _) f (fun _ => rfl) inj
  obtain ⟨φ, c, d⟩ := cone.extend (.id _) (.id _) (f.prodMap (.id _)) (fun _ => rfl) (inj.prodMap Function.injective_id)
  have y : φ.comp Q.y = Q.y.comp ψ := M.cone.ext (fun _ => by simp only [OpHom.comp_apply, a, hy.1, c]; rfl) fun _ => by simp only [OpHom.comp_apply, b, hy.2, d]; rfl
  have x : φ.comp Q.x = Q.x := M.cone.ext (fun _ => by simp only [OpHom.comp_apply, hx.1, c]; rfl) fun _ => by simp [hx.2, d]
  have one (a : 𝔽) : a = OpHom.ofFEmb (Sht.act (matrices L) (1 : Label n).1) a := (Variety.emb 𝔽 M.X.F).injective ((M.acts.one _).symm.trans (M.hom_emb 1 a))
  have left (s) : UltraPower.map late φ (UltraPower.map late Q.y (UltraPower.diag late s)) = UltraPower.map late Q.y (UltraPower.diag late (ψ s)) := by
    simp only [UltraPower.map_diag]; exact congrArg _ (DFunLike.congr_fun y s)
  refine ⟨UltraPower.map late φ, (UltraPower.mk_surjective late).forall.2 fun s : ℕ → M.X.F => ?_, by rintro _ ⟨s, rfl⟩; exact (left _).trans (congrArg _ (congrArg _ (a s))),
    fun v => (left _).trans (congrArg _ (congrArg (UltraPower.diag late) ((b v).trans (congrArg M.x (by simp [f, add_smul, Nat.cast_smul_eq_nsmul]))))), fun h =>
      h.act (g := 1) (g' := 1) ⟨⟨ψ, y, HodgeSquare.incl_comp fun s => (a s).trans (congrArg _ (one s))⟩, .id _, x, HodgeSquare.incl_comp (ψ := .id _) fun s => congrArg (Variety.emb 𝔽 M.X.F) (one s)⟩ (by simp)⟩
  change UltraPower.map late φ (UltraPower.map late Q.x (.mk late s)) = UltraPower.map late Q.x (.mk late s)
  simp only [UltraPower.map_mk]; exact congrArg _ (funext fun _ => DFunLike.congr_fun x _)

theorem nearly_total {S : Square L n} {f : P → S.R} {r : P → ℝ} (h : ∀ p, S.Nearly U θ (r p) (f p)) : S.Nearly U θ (∑ p, r p) (∑ p, f p) :=
  Finset.sum_hom_rel (r := S.Nearly U θ) nearly_zero fun p _ _ => (h p).add

theorem lies_mul {R : Type} [OpField R] {Z} {a b : R} : Lies Z a → Lies Z b → Lies Z (a * b) := (lying R Z).mul_mem

theorem lies_total {R : Type} [OpField R] {Z} {f : P → R} (h : ∀ p, Lies Z (f p)) : Lies Z (∑ p, f p) := (lying R Z).sum_mem fun p _ => h p

theorem fresh_apart {R : Type} [OpField R] {j : Site ↪ Site} {x : R} (h : Lies (.range j)ᶜ x) (z : R) : x ⫫ move j z :=
  h.apart (lies_move j (Nominal.lies z)) (by simpa using disjoint_compl_left)

theorem nearly_split {R : Type} [OpField R] {S : Square L n} {ι : Type} [Fintype ι] (y x : R →ₒ S.R) (poly : ∀ s, y s ∈ S.poly ∧ x s ∈ S.poly) {j : Site ↪ Site} {b c : P → R} {t : ι → P → R}
    {N : ι → R} (sum : ∑ k, ‖N k‖ ≤ 1) (scalar : ∀ k p, IsScalar (t k p)) (off : ∀ p, Lies (.range j)ᶜ (b p) ∧ Lies (.range j)ᶜ (c p)) (pη : 0 ≤ η)
    (h : ∀ k, S.Nearly U θ η (∑ p, y (t k p * b p) * x (c p))) : S.Nearly U θ η (∑ p, y (moveHom j (∑ k, t k p * N k) * b p) * x (c p)) := by
  convert (nearly_total fun k => (h k).tensor (sum_mem fun _ _ => mul_mem (poly _).1 (poly _).2) (fresh_apart (lies_total fun p =>
    lies_mul (y.lies_iff.2 (lies_mul (.of_fixed (scalar k p).2) (off p).1)) (x.lies_iff.2 (off p).2)) (y (N k))) (r := θ) (α := ‖N k‖)
    (.of_norm ((Variety.norm_hom (moveHom j) _).trans (y.rank_map _)).le)
    (by rw [sub_self, ← map_move j y (map_smul y)]; exact .of_poly (poly _).1) (norm_nonneg _)).mono le_rfl (show _ ≤ η by simpa [← Finset.mul_sum] using mul_le_of_le_one_right pη sum) using 1
  simp only [map_sum, Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_)
  obtain ⟨g, e⟩ := exists_move_eq j (t k p)
  rw [(fresh_apart (x.lies_iff.2 (off p).2) _).commute.right_comm, ← map_move j y (map_smul y), ← map_mul y, (fresh_apart (off p).1 _).commute.right_comm, map_mul (moveHom j), moveHom_apply, e,
    (scalar k p).2]; rfl

theorem nearly_shift (gen : Q.IsGenerated) {P' : Type} {v : P' → V} (B : Box v ε) {E} (units : Hall.IsUnits E) (i : P → P') {j : Site ↪ Site} {b c : P → M.X.Lim} (mb : ∀ p, b p ∈ bare M)
    (off : ∀ p, Lies (.range j)ᶜ (b p) ∧ Lies (.range j)ᶜ (c p)) (pη : 0 ≤ η) (h : (𝕊).Nearly U θ η (∑ p, (𝕊).fst (Diagonal.mono M (v (i p)) * b p : M.X.Lim) * (𝕊).snd (c p))) :
    (𝕊).Nearly U θ η (∑ p, (𝕊).fst (moveHom j (B.shift E (i p)) * (Diagonal.mono M (v (i p)) * b p) : M.X.Lim) * (𝕊).snd (c p)) := by
  obtain ⟨N, sum, e⟩ := B.exists_split units ⟨fun v => ⟨Diagonal.mono M v, Subring.mem_center_iff.2 fun _ => ((isScalar_mono v).commute _).symm⟩,
      Subtype.ext (AddChar.map_zero_eq_one _), fun _ _ => Subtype.ext (AddChar.map_add_eq_mul ..)⟩ fun a b ne => by
    have key {R : Type} [Ring R] (z : Subring.center R) : IsUnit z.1 → IsUnit z := fun ⟨u, e⟩ =>
      .of_mul_eq_one ⟨_, Set.units_inv_mem_center (a := u) (e ▸ z.2)⟩ (Subtype.ext (by simp [← e]))
    exact key _ (by simpa only [map_sub] using! (isUnit_sub (M := M) ne).map (UltraPower.diag late))
  simp only [e, AddChar.coe_mk]
  refine nearly_split (R := M.X.Lim) (S := 𝕊) (ι := Fin (B.n + 1)) (j := j) (b := fun p => Diagonal.mono M (v (i p)) * b p) (c := c) (N := N) (𝕊).fst (𝕊).snd
    (fun s => ⟨Pair.fst_mem (P := (𝕊).toPair) s, Pair.snd_mem (P := (𝕊).toPair) s⟩) (t := fun k p => Diagonal.mono M (k.1 • v (i p))) sum (fun _ _ => isScalar_mono _)
    (fun p => (off p).imp_left (lies_mul (.of_fixed (isScalar_mono _).2))) pη fun k => ?_
  obtain ⟨φ, x, y, z, near⟩ := exists_power (mem := mem) gen k
  have key {R R₂ : Type} [OpField R] [OpField R₂] (y : R →ₒ R₂) (φ : R₂ →ₒ R₂) {a b t u c} (h : φ (y a) = y u) (k : φ (y b) = y b) (l : φ c = c) (e : u = t * a) :
    φ (y (a * b) * c) = y (t * (a * b)) * c := by simp only [map_mul, h, k, l, e, mul_assoc]
  exact (congrArg _ ((map_sum φ ..).trans (Finset.sum_congr rfl fun p _ => key (R := M.X.Lim) (𝕊).fst φ (z _) (y _ (mb p)) (x _) (AddChar.map_add_eq_mul ..)))).mp (near h)

end FormsAsCovers.Summit.Robustness.Slow
