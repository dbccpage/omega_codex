import Gln.PadicHodgeTheory.DeRham.LocalToGlobal.Statement
import Gln.PadicHodgeTheory.DeRham.Global.Graphs
import Gln.PadicHodgeTheory.DeRham.Global.LevelShift
import Gln.PadicHodgeTheory.DeRham.Global.LinearSystem
import Gln.PadicHodgeTheory.DeRham.Global.BlockMatrices
import Gln.Reciprocity.FontaineMazur.Local.Transport.FarBoxes
import Gln.Reciprocity.FontaineMazur.Local.Towers.Windows

noncomputable section

open FontaineMazurTheory FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods FontaineMazurTheory.Character

namespace GlobalDeRham.Main

open Filter Function NumberField FontaineMazurTheory.Fine FontaineMazurTheory.Local.Transport
open Real (exp log)

variable {ℓ : ℕ} [Fact ℓ.Prime]

section Operators

variable {S : Scale ℕ} {P : ℕ → Traces.Points} {β : ∀ k, (P k).Pairing} {E : Elements S β} {L : ℕ → ℕ}
  {𝒪 : ℕ → Subring (DeRhamLocal.Ainf ℓ)} (𝔬 : Ops E L 𝒪)

theorem ops_zero (x : ∀ k, 𝒪 k) (h : ∀ᶠ k in atTop, (x k).1 ∈ DeRhamLocal.modulus ℓ (L k))
    (v : E.El fun k => ZMod (ℓ ^ L k)) : 𝔬.op x v = 0 :=
  (𝔬.op_int x (fun _ => 0) (h.mono fun k h => by simpa using h) v).trans
    ((DFunLike.congr_fun (E.map_congr (g := fun _ => 0) fun _ y => mulLeft_zero y) v).trans (E.zero_map v))

theorem ops_nat (c : ℕ → ℕ) (v : E.El fun k => ZMod (ℓ ^ L k)) :
    𝔬.op (fun k => (c k : 𝒪 k)) v = E.map (fun k => c k • AddMonoidHom.id (ZMod (ℓ ^ L k))) v :=
  (𝔬.op_int (fun k => (c k : 𝒪 k)) (fun k => (c k : ℤ)) (.of_forall fun k => natCast_sub_mem (𝒪 k) (L k) (c k)) v).trans
    (DFunLike.congr_fun (E.map_congr fun k y => mulLeft_natCast (c k) y) v)

theorem ops_pow (j : ℕ → ℕ) (v : E.El fun k => ZMod (ℓ ^ L k)) :
    𝔬.op (fun k => (ℓ : 𝒪 k) ^ j k) v = E.map (fun k => ℓ ^ j k • AddMonoidHom.id (ZMod (ℓ ^ L k))) v := by
  have : (fun k => (ℓ : 𝒪 k) ^ j k) = fun k => ((ℓ ^ j k : ℕ) : 𝒪 k) := funext fun k => (Nat.cast_pow ..).symm
  rw [this]
  exact ops_nat 𝔬 (fun k => ℓ ^ j k) v

theorem isDefHom_hom (x : ∀ k, 𝒪 k) : E.IsDefHom (hom 𝔬.op x) := 𝔬.isDef x

variable (E) {A : ℕ → Type} [∀ k, AddCommGroup (A k)] {d : Type} [Fintype d] (c : ∀ k, A k ≃+ (d → ZMod (ℓ ^ L k)))

theorem coord_nsmul (t : ℕ → ℕ) (a : d) (x : E.El A) :
    coord E c a (E.map (fun k => t k • AddMonoidHom.id (A k)) x) =
      E.map (fun k => t k • AddMonoidHom.id (ZMod (ℓ ^ L k))) (coord E c a x) := by
  rw [coord_eq, coord_eq]
  exact E.map_comm (fun k y => eval_nsmul (c k) (t k) a y) x

theorem coord_mulVec (f : ∀ k, A k →+ A k) (X : ∀ k, Matrix d d (ZMod (ℓ ^ L k)))
    (h : ∀ k y, c k (f k y) = (X k).mulVec (c k y)) (a : d) (x : E.El A) :
    coord E c a (E.map f x) =
      ∑ a', E.map (fun k => (X k a a').val • AddMonoidHom.id (ZMod (ℓ ^ L k))) (coord E c a' x) :=
  calc coord E c a (E.map f x) = E.map (fun k => ∑ a', ((X k a a').val • AddMonoidHom.id (ZMod (ℓ ^ L k))).comp
        ((Pi.evalAddMonoidHom (fun _ => ZMod (ℓ ^ L k)) a').comp (c k).toAddMonoidHom)) x := by
        rw [coord_eq]
        exact E.map_map _ (fun k y => eval_mulVec (c k) (h k y) a) x
    _ = ∑ a', E.map (fun k => ((X k a a').val • AddMonoidHom.id (ZMod (ℓ ^ L k))).comp
        ((Pi.evalAddMonoidHom (fun _ => ZMod (ℓ ^ L k)) a').comp (c k).toAddMonoidHom)) x :=
        E.sum_map x Finset.univ fun a' k => ((X k a a').val • AddMonoidHom.id (ZMod (ℓ ^ L k))).comp
          ((Pi.evalAddMonoidHom (fun _ => ZMod (ℓ ^ L k)) a').comp (c k).toAddMonoidHom)
    _ = _ := Finset.sum_congr rfl fun a' _ => by
        rw [coord_eq]
        exact E.comp_map _ _ x

variable (S P) in
theorem noise_small_const_mul_norm_of_moderate [∀ k, Finite (A k)] [S.Moderate A] {C : ℕ → Type} [∀ k, AddCommGroup (C k)]
    (f : ∀ k, A k →+ C k) (a : ℝ) : S.Small fun k => a * ‖(P k).noise (f k)‖ :=
  (S.short_const a).mul (g := fun k => ‖(P k).noise (f k)‖) <|
    (Scale.Moderate.bounded (S := S) (A := A)).mono fun k =>
      ((P k).norm_noise_sq (Traces.isUniform_addMonoidHom (f k))).trans_le (sub_le_self _ (Traces.logRange_nonneg _))

end Operators

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : AdicBase ℓ} {w r m : ℕ}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic}

instance moderate_zmod {q : ℕ} {T : Sites K Λ} (s : Situation T q) : s.scale.Moderate fun k => ZMod (ℓ ^ (m * k)) :=
  s.moderate (m * log ℓ) fun k => by
    rw [Nat.card_zmod, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
    have : 0 ≤ m * log ℓ := by positivity
    linarith

def raise {q : ℕ} {T : Sites K Λ} (s : Situation T q) (l : ℕ → ℝ) : Situation T q where
  filter := s.filter
  le_atTop := s.le_atTop
  u := l
  δ k := exp (l k - 1)
  le_δ k := Real.exp_le_exp.2 (sub_le_self _ (Real.sqrt_nonneg _))
  δ_le _ := le_rfl
  band := s.band
  isBand := s.isBand

section Boxes

variable (Z : FarBoxes T ℓ w R) {s : Situation T.toSites ℓ} (E : s.Model G) {D : Radii B.toBase} {l : ℕ → ℝ}
  {γ γ' : ℕ → K} {x : E.El (AdicReg B.toBase r)}

variable (D l γ) in
def box : AddSubgroup (E.El (AdicReg B.toBase r)) :=
  (E.group fun k => Z.point D k ⟨l k, γ k⟩).comap (E.map fun _ => .inl _ _)

theorem mem_box : x ∈ box Z E D l γ ↔ E.pair x 0 ∈ E.group fun k => Z.point D k ⟨l k, γ k⟩ := by
  rw [box, AddSubgroup.mem_comap, E.inl_map]

theorem isDef_box (far : ∀ k, Z.start k ≤ l k) : E.IsDef (box Z E D l γ) := by
  have : s.scale.IsCrudeSubgroup₂ fun k => Z.point D k ⟨l k, γ k⟩ := Z.crude s D (x := fun k => ⟨l k, γ k⟩) far
  unfold box
  infer_instance

theorem isDefHom_move (g : ℕ → Gal(Ω/ℚ)) : E.IsDefHom (move E R g) := by
  unfold move
  infer_instance

theorem move_mem (h : Fits D) (far : ∀ k, Z.start k ≤ l k) (g : ℕ → K) (e : ∀ k, γ' k * g k = γ k)
    (mem : x ∈ box Z E D l γ) : move E R (fun k => T.gal (g k)) x ∈ box Z E D l γ' := by
  have eq (k : ℕ) : (⟨l k, γ' k⟩ * ⟨0, g k⟩ : Pt K) = ⟨l k, γ k⟩ := Pt.ext (add_zero _) (e k)
  refine (mem_box Z E).2 (Z.flat E (x := fun k => ⟨l k, γ' k⟩) h far g ?_)
  simp only [eq]
  exact (mem_box Z E).1 mem

theorem move_inv_mem_iff (h : Fits D) (far : ∀ k, Z.start k ≤ l k) (τ : ℕ → K) :
    move E R (fun k => (T.gal (τ k * γ k))⁻¹) x ∈ box Z E D l γ ↔ x ∈ box Z E D l fun k => (τ k)⁻¹ := by
  refine ⟨fun mem => ?_, fun mem => ?_⟩
  · have := move_mem Z E (γ' := fun k => (τ k)⁻¹) h far (fun k => τ k * γ k) (fun k => inv_mul_cancel_left ..) mem
    have one : ((fun k => T.gal (τ k * γ k)) * fun k => (T.gal (τ k * γ k))⁻¹) = 1 := funext fun k => mul_inv_cancel _
    rwa [move_move, one, move_one] at this
  · have := move_mem Z E (γ' := γ) h far (fun k => (τ k * γ k)⁻¹) (fun k => by simp) mem
    simpa only [map_inv] using this

theorem move_inv_surjective (g : ℕ → Gal(Ω/ℚ)) (x : E.El (AdicReg B.toBase r)) :
    ∃ y, move E R (fun k => (g k)⁻¹) y = x := by
  have one : (fun k => (g k)⁻¹) * g = 1 := funext fun k => inv_mul_cancel _
  exact ⟨move E R g x, by rw [move_move, one, move_one]⟩

theorem le_dim_box (h : Fits D) (far : ∀ k, Z.start k ≤ s.u k) :
    (E.value fun k => r ^ 2 * degree D * k) ≤ E.dim (box Z E D s.u γ) := by
  have := isDef_box Z E (D := D) (γ := γ) far
  have := isDefHom_move (R := R) E fun k => T.gal (γ k)⁻¹
  refine ((Z.system far E).dim_box h).ge.trans (E.dim_le_of_injOn ((Z.system far E).box D) (box Z E D s.u γ)
    (move E R fun k => T.gal (γ k)⁻¹) (fun x mem => ?_) fun x _ e => move_injective E R _ (e.trans (map_zero _).symm))
  exact move_mem Z E (γ := fun _ => 1) h far (fun k => (γ k)⁻¹) (fun k => mul_inv_cancel _)
    ((mem_box Z E).2 ((Z.mem_box far E).1 mem))

theorem eq_zero_of_mem_box (step : HasStep B m) (far : ∀ k, Z.start k ≤ s.u k) {i e t : ℕ → ℕ} {ε η : ℝ} (h : Fits D)
    (h' : Fits (D + ε • growth ℓ B.toBase w)) (good : (Z.system far E).Good (D + ε • growth ℓ B.toBase w))
    (rate : HasRate s.scale i ε) (rate' : HasRate s.scale e η)
    (le : η * B.unit + degree (D + ε • growth ℓ B.toBase w) ≤ B.unit) (ht : ∀ k, t k ≤ m * e k)
    (mem : x ∈ box Z E D (fun k => s.u k + i k * log ℓ) γ)
    (zero : E.map (fun k => ℓ ^ t k • AddMonoidHom.id (AdicReg B.toBase r k)) x = 0) : x = 0 := by
  have eq (k : ℕ) : (s.point k * ⟨i k * log ℓ, γ k⟩ : Pt K) = ⟨s.u k + i k * log ℓ, γ k⟩ := Pt.ext rfl (one_mul _)
  have mem' : move E R (fun k => T.gal (γ k)) x ∈ (Z.system far E).box (D + ε • growth ℓ B.toBase w) := by
    refine Z.acts_mem_box far E (φ := fun k => ⟨i k * log ℓ, γ k⟩) (z := 0) h h' rate (fun _ => rfl) ?_
    simp only [eq]
    exact (mem_box Z E).1 mem
  have key : (fun k => B.gen ^ e k) • x = 0 :=
    E.map_eq_zero_of_ker_le (g := fun k => DistribSMul.toAddMonoidHom (AdicReg B.toBase r k) (B.gen ^ e k))
      (fun k a ha => pow_smul_eq_zero step.associated (ht k) ha) zero
  refine move_injective E R (fun k => T.gal (γ k)) ((good rate' le _ mem' ?_).trans (map_zero _).symm)
  rw [← move_smul, key, map_zero]

end Boxes

variable {n : Type} [Fintype n] [DecidableEq n]

theorem sq_mul_unit (step : HasStep B m) (b : Module.Basis n ℤ_[ℓ] (Matrix (Fin r) (Fin r) B.Adic)) :
    r ^ 2 * B.unit = Fintype.card n * (m * log ℓ) := by
  have := log_card_adicReg B.toBase r 1
  rw [Nat.card_congr (step.regCoords b 1).toEquiv, log_card_fun, mul_one, Nat.cast_one, one_mul] at this
  exact this.symm

variable (B w) in
theorem degree_growth :
    degree (growth ℓ B.toBase w) = (Fintype.card (InfinitePlace B.E) * w : ℕ) * log ℓ := by
  simp only [degree_apply, growth, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

section Solutions

variable (step : HasStep B m) (b : Module.Basis n ℤ_[ℓ] (Matrix (Fin r) (Fin r) B.Adic)) (ι : Type) [Fintype ι]
  [DecidableEq ι]

variable (ℓ m n) in
abbrev MovingGraphRegister (k : ℕ) : Type := (n ⊕ ι × Option n) ⊕ (ι × n ⊕ ι × Option n) → ZMod (ℓ ^ (m * k))

variable (ℓ m n) in
abbrev ConstantGraphRegister (k : ℕ) : Type := (ι × n ⊕ n) ⊕ (Option n ⊕ ι × Option n) → ZMod (ℓ ^ (m * k))

variable (G) in
def test (k : ℕ) : G.points.Point (((AdicReg B.toBase r k × NoDigits r) × MovingGraphRegister ℓ m n ι k) ×
    ((AdicReg B.toBase r k × NoDigits r) × ConstantGraphRegister ℓ m n ι k)) :=
  G.points.noise (link ι (Option n) (D := NoDigits r) (step.regCoords b k))

omit [DecidableEq n] [DecidableEq ι] in
variable (B r m n) in
theorem finite_reg (k : ℕ) : Finite (((AdicReg B.toBase r k × NoDigits r) × MovingGraphRegister ℓ m n ι k) ×
    ((AdicReg B.toBase r k × NoDigits r) × ConstantGraphRegister ℓ m n ι k)) := by
  have : Finite (MovingGraphRegister ℓ m n ι k) := inferInstance
  have : Finite (ConstantGraphRegister ℓ m n ι k) := inferInstance
  have : Finite (AdicReg B.toBase r k × NoDigits r) := inferInstance
  infer_instance

omit [DecidableEq n] [DecidableEq ι] in
variable (B r m n) in
theorem moderate_reg (s : Situation T.toSites ℓ) : s.scale.Moderate fun k => ((AdicReg B.toBase r k × NoDigits r) × MovingGraphRegister ℓ m n ι k) ×
    ((AdicReg B.toBase r k × NoDigits r) × ConstantGraphRegister ℓ m n ι k) := by
  have : s.scale.Moderate fun k => (AdicReg B.toBase r k × NoDigits r) × MovingGraphRegister ℓ m n ι k := inferInstance
  have : s.scale.Moderate fun k => (AdicReg B.toBase r k × NoDigits r) × ConstantGraphRegister ℓ m n ι k := inferInstance
  infer_instance

theorem small_test (s : Situation T.toSites ℓ) (a : ℝ) : s.scale.Small fun k => a * ‖test G step b ι k‖ :=
  have := finite_reg B r m n ι
  have := moderate_reg B r m n ι s
  noise_small_const_mul_norm_of_moderate s.scale (fun _ => G.points) (fun k => link ι (Option n) (D := NoDigits r) (step.regCoords b k)) a

variable {ι} (Z : FarBoxes T ℓ w R) (s : Situation T.toSites ℓ) {D : Radii B.toBase} {χ : Gal(Ω/ℚ) →* ℤ_[ℓ]ˣ}
  {res : DeRhamLocal.PadicAbsoluteGaloisGroup₃ ℓ →* Gal(Ω/ℚ)} (𝔷 : ∀ k, Pack χ res (leftRep R b) ι (m * k)) {𝒪 : ℕ → Subring (DeRhamLocal.Ainf ℓ)}
  (τ γ : ℕ → K) (hΦ : ∀ k a a', (𝔷 k).Φ (T.gal (τ k * γ k)) a a' ∈ 𝒪 k) (hH : ∀ k a a', (𝔷 k).H a a' ∈ 𝒪 k)
  (y : ∀ k, G.points.Point (MovingGraphRegister ℓ m n ι k)) (y' : ∀ k, G.points.Point (ConstantGraphRegister ℓ m n ι k))

theorem exists_sol (E : s.Model G) (𝔬 : Ops E (fun k => m * k) 𝒪) (fits : Fits D) {l : ℕ → ℝ}
    (far : ∀ k, Z.start k ≤ l k) (crude : s.scale.IsCrudeSubgroup₂ y) (obj58 : s.scale.IsCrudeSubgroup₂ y')
    (hY : ∀ z, z ∈ E.group y ↔ ∀ a, E.proj (.inr a) z = ∑ a', 𝔬.op (fun k => ⟨_, hΦ k a a'⟩) (E.proj (.inl a') z))
    (hW : ∀ z, z ∈ E.group y' ↔ ∀ a, E.proj (.inr a) z = ∑ a', 𝔬.op (fun k => ⟨_, hH k a a'⟩) (E.proj (.inl a') z)) :
    ∃ (M M' : Matrix (Option n) n (∀ k, 𝒪 k))
      (Sol : AddSubgroup (E.El fun k => AdicReg B.toBase r k × AdicReg B.toBase r k)),
      (∀ k, MatrixCongruentModulus (m * k) (M.map (at' 𝒪 k)) ((𝔷 k).A (T.gal (τ k * γ k))) ∧
        MatrixCongruentModulus (m * k) (M'.map (at' 𝒪 k)) ((𝔷 k).A' (T.gal (τ k * γ k)))) ∧ E.IsDef Sol ∧
      (E.dim Sol = E.value fun k => (s.pairing G k).pair (test G step b ι k)
        (G.points.sum (G.points.sum (Z.point D k ⟨l k, γ k⟩) (y k))
          (G.points.sum (Z.point D k ⟨l k, (τ k)⁻¹⟩) (y' k)))) ∧
      ∀ μ' μ, E.pair (move E R (fun k => (T.gal (τ k * γ k))⁻¹) μ') μ ∈ Sol ↔
        (μ' ∈ box Z E D l fun k => (τ k)⁻¹) ∧ (μ ∈ box Z E D l fun k => (τ k)⁻¹) ∧
        ∀ t, ∑ a, 𝔬.op (M t a) (coord E (step.regCoords b) a μ') =
          ∑ a, 𝔬.op (M' t a) (coord E (step.regCoords b) a μ) := by
  obtain ⟨Ψ, σ, h, R', M, M', eY, eW, cg, left, right⟩ :=
    exists_system (L := fun k => m * k) 𝔬.op 𝔷 (fun k => T.gal (τ k * γ k)) hΦ hH
  have c₁ : s.scale.IsCrudeSubgroup₂ fun k => Z.point D k ⟨l k, γ k⟩ := Z.crude s D (x := fun k => ⟨l k, γ k⟩) far
  have c₂ : s.scale.IsCrudeSubgroup₂ fun k => Z.point D k ⟨l k, (τ k)⁻¹⟩ := Z.crude s D (x := fun k => ⟨l k, (τ k)⁻¹⟩) far
  have c₃ := c₁.sum crude
  have c₄ := c₂.sum obj58
  have c₅ := c₃.sum c₄
  have := finite_reg B r m n ι
  have := moderate_reg B r m n ι s
  obtain ⟨Sol, isDef, dim, mem⟩ := exists_solutions E (L := fun k => m * k) (D := fun _ => NoDigits r)
    (step.regCoords b) Ψ σ h R' (E.group fun k => Z.point D k ⟨l k, γ k⟩)
    (E.group fun k => Z.point D k ⟨l k, (τ k)⁻¹⟩) (E.group y) (E.group y') (noDigits_eq E)
    (fun z => (hY z).trans (forall_congr' fun a => Eq.congr_right (Finset.sum_congr rfl fun a' _ => eY a a' _)))
    (fun z => (hW z).trans (forall_congr' fun a => Eq.congr_right (Finset.sum_congr rfl fun a' _ => eW a a' _)))
  refine ⟨M, M', Sol, cg, isDef, dim.trans ?_, fun μ' μ => (mem _ _).trans
    (and_congr ((mem_box Z E).symm.trans (move_inv_mem_iff Z E fits far τ))
      (and_congr (mem_box Z E (γ := fun k => (τ k)⁻¹)).symm (forall_congr' fun t => Eq.congr ?_ ?_)))⟩
  · have eq : (E.group fun k => G.points.sum (G.points.sum (Z.point D k ⟨l k, γ k⟩) (y k))
        (G.points.sum (Z.point D k ⟨l k, (τ k)⁻¹⟩) (y' k))) =
        E.prod (E.prod (E.group fun k => Z.point D k ⟨l k, γ k⟩) (E.group y))
          (E.prod (E.group fun k => Z.point D k ⟨l k, (τ k)⁻¹⟩) (E.group y')) :=
      (E.group_sum (h := c₃) (k := c₄)).trans
        (congrArg₂ E.prod (E.group_sum (h := c₁) (k := crude)) (E.group_sum (h := c₂) (k := obj58)))
    rw [← eq]
    exact E.dim_group_inf_ker _ (h := c₅) fun k => link ι (Option n) (D := NoDigits r) (step.regCoords b k)
  · refine left (fun a => coord E (step.regCoords b) a μ') _ (fun a => ?_) t
    refine (coord_mulVec E (L := fun k => m * k) (step.regCoords b) (fun k => acts k R (T.gal (τ k * γ k))⁻¹)
      (fun k => (leftRep R b (T.gal (τ k * γ k))⁻¹).map (PadicInt.toZModPow (m * k)))
      (fun k x => step.regCoords_acts b k R _ x) a μ').trans (Finset.sum_congr rfl fun a' _ => ?_)
    exact (ops_nat 𝔬 (fun k => (PadicInt.toZModPow (m * k) (leftRep R b (T.gal (τ k * γ k))⁻¹ a a')).val) _).symm
  · exact right (fun a => coord E (step.regCoords b) a μ) t

theorem small_source (fits : Fits D) (far : ∀ k, Z.start k ≤ s.u k) (crude : s.scale.IsCrudeSubgroup₂ y)
    (obj58 : s.scale.IsCrudeSubgroup₂ y') (ops : ∀ E : s.Model G, ∃ 𝔬 : Ops E (fun k => m * k) 𝒪,
      (∀ z, z ∈ E.group y ↔ ∀ a, E.proj (.inr a) z = ∑ a', 𝔬.op (fun k => ⟨_, hΦ k a a'⟩) (E.proj (.inl a') z)) ∧
      ∀ z, z ∈ E.group y' ↔ ∀ a, E.proj (.inr a) z = ∑ a', 𝔬.op (fun k => ⟨_, hH k a a'⟩) (E.proj (.inl a') z))
    (law : ∀ᶠ k in atTop, MatrixCongruentModulus (m * k) ((𝔷 k).A (T.gal (τ k * γ k))) ((𝔷 k).A' (T.gal (τ k * γ k)))) :
    s.scale.Small fun k => r ^ 2 * degree D * k - (s.pairing G k).pair (test G step b ι k)
      (G.points.sum (G.points.sum (Z.point D k ⟨s.u k, γ k⟩) (y k))
        (G.points.sum (Z.point D k ⟨s.u k, (τ k)⁻¹⟩) (y' k))) := by
  obtain ⟨E, hE⟩ := s.exists_model G
  obtain ⟨𝔬, hY, hW⟩ := ops E
  obtain ⟨M, M', Sol, cg, isDef, dim, mem⟩ := exists_sol step b Z s 𝔷 τ γ hΦ hH y y' E 𝔬 fits far crude obj58 hY hW
  have := isDef_box Z E (D := D) (γ := fun k => (τ k)⁻¹) far
  refine (hE _).1 ((E.value_sub _ _).trans_le (sub_nonpos.2 ?_))
  refine (le_dim_box Z E (γ := fun k => (τ k)⁻¹) fits far).trans ((E.dim_le_of_surjOn Sol
    (box Z E D s.u fun k => (τ k)⁻¹) E.snd fun μ hμ => ⟨_, (mem μ μ).2 ⟨hμ, hμ, fun t => ?_⟩, E.snd_pair _ _⟩).trans dim.le)
  exact Finset.sum_congr rfl fun a _ => op_congr (L := fun k => m * k) (ops_zero 𝔬)
    (law.mono fun k h => (((cg k).1.trans h).trans (cg k).2.symm) t a) _

theorem small_target (fits : Fits D) {l : ℕ → ℝ} (far : ∀ k, Z.start k ≤ l k) (crude : s.scale.IsCrudeSubgroup₂ y)
    (obj58 : s.scale.IsCrudeSubgroup₂ y') {c j₀ t : ℕ → ℕ} (le : ∀ k, c k ≤ m * k)
    (root : ∀ k, WittVector.teichmuller ℓ (DeRhamLocal.rt (j₀ k) (DeRhamLocal.pF ℓ)) ∈ 𝒪 k)
    (ops : ∀ E : s.Model G, ∃ 𝔬 : Ops E (fun k => m * k) 𝒪,
      (∀ z, z ∈ E.group y ↔ ∀ a, E.proj (.inr a) z = ∑ a', 𝔬.op (fun k => ⟨_, hΦ k a a'⟩) (E.proj (.inl a') z)) ∧
      (∀ z, z ∈ E.group y' ↔ ∀ a, E.proj (.inr a) z = ∑ a', 𝔬.op (fun k => ⟨_, hH k a a'⟩) (E.proj (.inl a') z)) ∧
      Injective (𝔬.op fun k => ⟨_, root k⟩))
    (inj : ∀ E : s.Model G, ∀ x ∈ box Z E D l fun k => (τ k)⁻¹,
      E.map (fun k => ℓ ^ (m * k - c k) • AddMonoidHom.id (AdicReg B.toBase r k)) x = 0 → x = 0)
    (law : ∀ᶠ k in atTop, ∃ (x : Fin 5 → DeRhamLocal.Ainf ℓ) (ω : n → ℤ) (j : ℕ), (∀ a, x a ∈ 𝒪 k) ∧
      IsTarget (m * k) (c k) (j₀ k) (t k) ((𝔷 k).A (T.gal (τ k * γ k))) ((𝔷 k).A' (T.gal (τ k * γ k))) x ω j) :
    s.scale.Small fun k => (s.pairing G k).pair (test G step b ι k)
      (G.points.sum (G.points.sum (Z.point D k ⟨l k, γ k⟩) (y k))
        (G.points.sum (Z.point D k ⟨l k, (τ k)⁻¹⟩) (y' k))) - (Fintype.card n * (c k * log ℓ) - t k * log ℓ) := by
  obtain ⟨E, hE⟩ := s.exists_model G
  obtain ⟨𝔬, hY, hW, injective⟩ := ops E
  obtain ⟨M, M', Sol, cg, isDef, dim, mem⟩ := exists_sol step b Z s 𝔷 τ γ hΦ hH y y' E 𝔬 fits far crude obj58 hY hW
  obtain ⟨rows, kills, F, f, j, small, hj, ker, range⟩ := exists_target (L := fun k => m * k) (c := c) (t := t)
    (M := M) (M' := M') (ops_zero 𝔬) root injective
    (law.mono fun k ⟨x, ω, j, hx, h⟩ => ⟨x, ω, j, hx, h.congr (cg k).1 (cg k).2⟩)
  have diag (x μ : E.El (AdicReg B.toBase r)) (h : E.pair x μ ∈ Sol) :
      x = move E R (fun k => (T.gal (τ k * γ k))⁻¹) μ ∧ (μ ∈ box Z E D l fun k => (τ k)⁻¹) ∧
        ∑ a, hom 𝔬.op (M none a - M' none a) (coord E (step.regCoords b) a μ) = 0 := by
    obtain ⟨μ', rfl⟩ := move_inv_surjective (R := R) E (fun k => T.gal (τ k * γ k)) x
    obtain ⟨h', hμ, eq⟩ := (mem μ' μ).1 h
    have same : μ' = μ := by
      refine sub_eq_zero.1 (inj E _ (sub_mem h' hμ) (coord_ext E (L := fun k => m * k) (step.regCoords b) fun a => ?_))
      refine (coord_nsmul E (L := fun k => m * k) (step.regCoords b) (fun k => ℓ ^ (m * k - c k)) a _).trans ?_
      refine (ops_pow 𝔬 (fun k => m * k - c k) _).symm.trans ?_
      rw [map_zero, map_sub (coord E (step.regCoords b) a)]
      exact rows (fun a => coord E (step.regCoords b) a μ) (fun a => coord E (step.regCoords b) a μ') eq a
    subst same
    refine ⟨rfl, hμ, (Finset.sum_congr rfl fun a _ => op_sub 𝔬.op _ _ _).trans ?_⟩
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (eq none)
  have hz (a : n) : E.IsDefHom (hom 𝔬.op (M none a - M' none a)) := isDefHom_hom 𝔬 _
  have hF := isDefHom_hom 𝔬 F
  have hf := isDefHom_hom 𝔬 f
  have mem' (μ) (h : μ ∈ Sol.map E.snd) : (μ ∈ box Z E D l fun k => (τ k)⁻¹) ∧
      ∑ a, hom 𝔬.op (M none a - M' none a) (coord E (step.regCoords b) a μ) = 0 := by
    obtain ⟨z, hz, rfl⟩ := h
    exact (diag (E.fst z) (E.snd z) (by rwa [E.pair_fst_snd])).2
  have h₁ : E.dim (Sol.map E.snd) = E.dim Sol := E.dim_map Sol E.snd <| E.forall_pair.2 fun x μ h e => by
    rw [E.snd_pair] at e
    rw [(diag x μ h).1, e, map_zero, E.pair_zero]
  have h₂ : E.dim (Sol.map E.snd) + (E.value fun k => (m * k : ℕ) * log ℓ) ≤
      (E.value fun k => Fintype.card n * (c k * log ℓ)) + E.dim (hom 𝔬.op F).ker :=
    dim_le_of_row E (L := fun k => m * k) (step.regCoords b) (fun a => hom 𝔬.op (M none a - M' none a))
      (Sol.map E.snd) le (fun μ h => (mem' μ h).2) (fun μ h => inj E μ (mem' μ h).1)
      (fun a v => (congrArg (hom 𝔬.op (M none a - M' none a)) (ops_pow 𝔬 c v)).symm.trans (kills a v))
      (hom 𝔬.op F) range
  have h₃ : E.dim (hom 𝔬.op F).ker ≤ E.dim (hom 𝔬.op f).ker := E.dim_mono fun v hv => ker v hv
  have h₄ : E.dim (hom 𝔬.op f).ker ≤ E.value fun k => j k * log ℓ := 𝔬.dim_ker f j small
  have h₅ : (E.value fun k => j k * log ℓ + t k * log ℓ) ≤ E.value fun k => (m * k : ℕ) * log ℓ :=
    E.value_le (s.small_of_eventually (s.scale.small_const 0) ((hj.filter_mono s.le_atTop).mono fun k h => by
      rw [sub_nonpos, ← add_mul, ← Nat.cast_add]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (Real.log_natCast_nonneg ℓ)))
  rw [E.value_add] at h₅
  refine (hE _).1 ((E.value_sub _ _).trans_le (sub_nonpos.2 (dim.ge.trans (le_of_le_of_eq ?_ (E.value_sub _ _).symm))))
  linarith

end Solutions

end GlobalDeRham.Main

namespace GlobalDeRham

open Main Filter NumberField FontaineMazurTheory.Fine FontaineMazurTheory.Local.Transport
open Real (exp log)

theorem isAdmissible_leftRep {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (loc : DeRhamLocal.Loc ℓ) {B : AdicBase ℓ} {bad : Finset ℕ} {w r m : ℕ} [NeZero r]
    {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} (form : IsIntegralForm B bad w R) (step : HasStep B m)
    {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n ℤ_[ℓ] (Matrix (Fin r) (Fin r) B.Adic))
    (e : Ω →+* PadicAlgCl ℓ) : DeRhamLocal.IsAdmissible ((leftRep R b).comp (Periods.restrict e)) := by
  by_contra not
  obtain ⟨Λ, G, _, _, K, _, _, T, M, rank, -, windows⟩ := exists_galoisTower_hasWindows Ω
  obtain ⟨m₀, principle⟩ := exists_move T rank windows e
  obtain ⟨Z⟩ := form.nonempty_farBoxes T ℓ
  have cont := continuous_leftRep step R b form
  obtain ⟨P, Q, ε, ν, 𝔷, lt, pos, εQ, law⟩ := Main.exists_packs (χ := cyclo ℓ) (res := Periods.restrict e)
    (σ := leftRep R b) loc (cyclo_restrict_eq e) (cont.comp (Main.continuous_res e _ (Periods.restrict_apply e))) not
    (r ^ 2 * (Fintype.card (InfinitePlace B.E) * w)) m₀ step.pos
  obtain ⟨i, hi⟩ : ∃ i : ℕ → ℕ, ∀ k, i k = ⌊ε * (m * k : ℕ)⌋₊ := ⟨_, fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℕ, ∀ k, κ k = ⌈((m * k : ℕ) : ℝ) ^ (1 / 3 : ℝ)⌉₊ := ⟨_, fun _ => rfl⟩
  replace law := law i κ hi hκ
  have near {a : ℕ} {γ : Gal(Ω/ℚ)} : γ ∈ cycLevel Ω ℓ a ↔ Main.Near a (cyclo ℓ γ) := mem_cycLevel
  choose N₁ index one using fun k => Main.exists_level cont (m * k)
  obtain ⟨N, N', y, y', mild, hN, regular, regular', crude, generic⟩ := exists_graphs T windows e (r := m)
    (c := (3 + Fintype.card n * Fintype.card n) * m) (fun k => (𝔷 k).Φ) (fun k => (𝔷 k).H)
    (fun k => cycLevel Ω ℓ (3 * (m * k)) ⊓ N₁ k) (fun k => Main.index_inf_le (index_cycLevel _) (index k))
    (fun k => (𝔷 k).small_Φ) (fun k => (𝔷 k).small_H)
    (fun k γ g hg => (𝔷 k).level_Φ γ g (near.1 (Main.mem_inf.1 hg).1) (one k g (Main.mem_inf.1 hg).2))
    (fun k => (𝔷 k).moves_Φ) (fun k => (𝔷 k).S) (fun k => (𝔷 k).finite) (fun k => (𝔷 k).near_int) fun k => i k + κ k
  have lpos : 0 < log ℓ := Real.log_pos (Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt)
  obtain ⟨card, fits, fits', size⟩ := Main.sizes pos εQ B.unit_pos lpos (NeZero.ne r) step.pos (Main.sq_mul_unit step b) lt
  obtain ⟨D, hD, hD'⟩ : ∃ D : Radii B.toBase,
      degree D = ε * Q * B.unit - ε * m * ((Fintype.card (InfinitePlace B.E) * w : ℕ) * log ℓ) ∧
      degree (D + (ε * m) • growth ℓ B.toBase w) = ε * Q * B.unit :=
    ⟨(ε * Q) • logs B.ϖ - (ε * m) • growth ℓ B.toBase w,
      by rw [map_sub, map_smul, map_smul, degree_logs_ϖ, Main.degree_growth, smul_eq_mul, smul_eq_mul],
      by rw [sub_add_cancel, map_smul, degree_logs_ϖ, smul_eq_mul]⟩
  rw [← hD] at fits size
  rw [← hD'] at fits'
  replace fits : Fits D := fits
  replace fits' : Fits (D + (ε * m) • growth ℓ B.toBase w) := fits'
  obtain ⟨s, C, ⟨far, good, τ, 𝒪, hΦ, hH, root, hτ, hS, -, ops⟩, moves⟩ := principle _ _ (fun k => N k ⊓ Z.level k)
    (fun k => N' k ⊓ Z.level k) (fun k x => G.points.sum (Z.point D k x) (y k x))
    (fun k x => G.points.sum (Z.point D k x) (y' k x)) ν i _ (mild.inf Z.mild)
    (((Z.regular fits).mono (fun _ => inf_le_right) fun _ => le_rfl).sum
      (regular.mono (fun _ => inf_le_left) fun _ => le_rfl))
    (((Z.regular fits).mono (fun _ => inf_le_right) fun _ => le_rfl).sum
      (regular'.mono (fun _ => inf_le_left) fun _ => le_rfl))
    (law.mono fun k h => ⟨h.1, h.2.1, fun g hg => near.2
      ((near.1 (Main.mem_inf.1 (hN k (Main.mem_inf.1 hg).1)).1).mono (h.2.2.1.trans (by omega)))⟩)
    ((T.generic_le ℓ Z.start).and ((Z.eventually_good fits').and generic))
  obtain ⟨j, hj⟩ := (moves.mono fun k h => h.2 (τ k)⁻¹ (Main.test G step b (Fin (P + 1)) k)).choice
  obtain ⟨x, hx⟩ := hj.choice
  have turn (k : ℕ) (γ : K) : cyclo ℓ (T.gal (τ k * γ)) = cyclo ℓ (T.gal γ) := by rw [map_mul, map_mul, hτ, one_mul]
  have up (k : ℕ) : s.u k ≤ s.u k + i k * log ℓ := le_add_of_nonneg_right (by positivity)
  have far' (k : ℕ) : Z.start k ≤ s.u k + i k * log ℓ := (far k).trans (up k)
  have source : s.scale.Small fun k => r ^ 2 * degree D * k -
      (G.pairingAt (exp (s.u k + i k * log ℓ - 1) • T.depth (s.band k))).pair (Main.test G step b (Fin (P + 1)) k)
        (G.points.sum (G.points.sum (Z.point D k ⟨s.u k + i k * log ℓ, j k⟩) (y k ⟨s.u k + i k * log ℓ, j k⟩))
          (G.points.sum (Z.point D k ⟨s.u k + i k * log ℓ, (τ k)⁻¹⟩) (y' k ⟨s.u k + i k * log ℓ, (τ k)⁻¹⟩))) :=
    Main.small_source step b Z (Main.raise s fun k => s.u k + i k * log ℓ) 𝔷 τ j (fun k => hΦ k _) hH
      (fun k => y k ⟨s.u k + i k * log ℓ, j k⟩) (fun k => y' k ⟨s.u k + i k * log ℓ, (τ k)⁻¹⟩) fits far'
      (crude _ fun k => ⟨s.u k + i k * log ℓ, j k⟩).1 (crude _ fun k => ⟨s.u k + i k * log ℓ, (τ k)⁻¹⟩).2
      (fun E => (ops (fun k => exp (s.u k + i k * log ℓ - 1)) (fun k => s.u k + i k * log ℓ)
        ⟨(Main.raise s fun k => s.u k + i k * log ℓ).δ_pos, (Main.raise s fun k => s.u k + i k * log ℓ).δ_le_half⟩ E).imp
          fun _ h => ⟨h.1 j, h.2.1⟩)
      ((law.and hx).mono fun k h => h.1.2.2.2.source _ (by rw [turn]; exact near.1 h.2.1))
  have below : Witt.Below s.δ fun k => s.u k + i k * log ℓ := Witt.Below.mono ⟨s.δ_pos, s.δ_le_half⟩ up
  have rate : HasRate s.scale i (ε * m) := s.scale.small_one.mono fun k => by
    rw [hi]
    exact Main.abs_floor_sub_le pos m k
  have rate' : HasRate s.scale (fun k => ⌈(1 - ε * Q) * k⌉₊ + Q) (1 - ε * Q + 0) :=
    (hasRate_ceil (sub_nonneg.2 εQ.le)).add (hasRate_const Q)
  have target := Main.small_target step b Z s 𝔷 τ x (fun k => hΦ k _) hH
    (fun k => y k ⟨s.u k + i k * log ℓ, x k⟩) (fun k => y' k ⟨s.u k + i k * log ℓ, (τ k)⁻¹⟩) fits far'
    (crude _ fun k => ⟨s.u k + i k * log ℓ, x k⟩).1 (crude _ fun k => ⟨s.u k + i k * log ℓ, (τ k)⁻¹⟩).2
    (c := fun k => Q * i k) (t := fun k => (r ^ 2 * (Fintype.card (InfinitePlace B.E) * w) + 1) * i k)
    (fun k => by rw [hi]; exact Main.mul_floor_le pos εQ _) root
    (fun E => (ops s.δ (fun k => s.u k + i k * log ℓ) below E).imp fun _ h => ⟨h.1 x, h.2.1,
      h.2.2 (Main.tendsto_ratio step.pos s.δ_pos (moves.mono fun _ h => h.1) hκ)⟩)
    (fun E z mem zero => Main.eq_zero_of_mem_box Z E step far (t := fun k => m * k - Q * i k) fits fits' (good far E)
      rate rate' (by rw [hD']; exact le_of_eq (by ring)) (fun k => by rw [hi]; exact Main.exponent_le step.pos k) mem zero)
    ((law.and hx).mono fun k h => by
      obtain ⟨z, ω, a, mem, ht⟩ := h.1.2.2.2.target (T.gal (τ k * x k)) (by rw [turn]; exact near.1 h.2.2.1)
        (by rw [turn]; exact mt near.2 h.2.2.2.1)
      exact ⟨z, ω, a, fun c => hS k (mem c), ht⟩)
  have small : s.scale.Small fun k => ε * m * log ℓ * k :=
    s.small_of_eventually ((source.add target).add (Main.small_test step b (Fin (P + 1)) s C))
      ((hx.filter_mono s.le_atTop).mono fun k h => Main.final_le pos lpos card lt size (hi k) h.2.2.2)
  have apos : 0 < ε * m * log ℓ := by have := step.pos; positivity
  obtain ⟨k, le, kpos⟩ := ((s.small_iff.1 small _ (half_pos apos)).and
    ((eventually_gt_atTop 0).filter_mono s.le_atTop)).exists
  have : (0 : ℝ) < k := Nat.cast_pos.2 kpos
  nlinarith [mul_pos apos this]

end GlobalDeRham
