import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.IsogenyMatrices
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Homomorphisms
import Gln.GaussianModel.Foundations.Ultralimits.Completeness
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.EigenvalueRanks
noncomputable section
namespace SteinbergRankThree.Isogeny.World
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
variable {L L' : Lin} {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] {R S : Type*} [Ring R] [Ring S]

def endOf (x : Op L) : L.Map Unit Unit := ⟨fun v u => x (v u), x.graph, by simp [unit_fun_eq]⟩

@[simp] theorem endOf_apply (x : Op L) (v) : endOf x v = fun u => x (v u) := rfl

theorem graph_endOf (x : Op L) : (endOf x).graph = x.graph := by ext; simp [mem_iff_rel, unit_fun_eq]

def asEnd : Op L ≃+* L.Map Unit Unit := .ofBijective (⟨⟨⟨endOf, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ : Op L →+* L.Map Unit Unit)
  ⟨fun x y (h : endOf x = endOf y) => Op.graph_inj.1 (by rw [← graph_endOf, h, graph_endOf]), fun f =>
    ((Op.exists_graph (Γ := f.graph)).2 (by simp)).imp fun x h => Lin.Map.graph_injective ((graph_endOf x).trans h)⟩

@[simp] theorem asEnd_apply (x : Op L) (v) : asEnd x v = fun u => x (v u) := rfl

@[simp] theorem graph_asEnd (x : Op L) : (asEnd x).graph = x.graph := graph_endOf x

@[simp] theorem graph_asEnd_symm (f : L.Map Unit Unit) : (asEnd.symm f).graph = f.graph := by rw [← graph_asEnd, RingEquiv.apply_symm_apply]

theorem rk_asEnd [Ranked L] (x : Op L) : rk (asEnd x).range = ‖x‖ := by rw [← Op.rk_range]; congr 1; ext; simp [exists_unit_fun, unit_fun_eq]

open Classical in
def matGraph (M : Matrix α β (Op L)) : L.Sub (β ⊕ α) := Op.null fun a => Sum.elim (M a) fun b => if a = b then -1 else 0

theorem rel_matGraph {M : Matrix α β (Op L)} {v w} : (matGraph M).Rel v w ↔ (fun a => ∑ b, M a b (v b)) = w := by
  classical
  simp [matGraph, Lin.Sub.Rel, DFunLike.ite_apply, add_neg_eq_zero, funext_iff]

def matMap (M : Matrix α β (Op L)) : L.Map β α := ⟨fun v a => ∑ b, M a b (v b), matGraph M, fun _ _ => rel_matGraph⟩

variable (M : Matrix α β (Op L))

@[simp] theorem matMap_apply (v) : matMap M v = fun a => ∑ b, M a b (v b) := rfl

theorem graph_matMap : (matMap M).graph = matGraph M := by ext; simp [mem_iff_rel, rel_matGraph]

theorem hasMap_matMap {P : Class L} {M : Matrix α β (Op L)} (h : ∀ a b, P (M a b).graph) : P.HasMap (matMap M) := by
  rw [Class.HasMap, graph_matMap]
  refine Op.null_mem fun a => Sum.forall.2 ⟨h a, fun b => ?_⟩
  rw [Sum.elim_inr, ← graph_asEnd]; split
  · rw [map_neg, _root_.map_one]; exact Class.HasMap.one.neg
  · rw [map_zero]; exact Class.HasMap.zero

theorem map_matGraph (φ : Hom L L') : φ (matMap M).graph = (matMap (M.map (Op.mapHom φ))).graph := by
  have {ι κ : Type} [Fintype ι] [Fintype κ] (A : κ → ι → Op L) : φ (Op.null A) = Op.null fun k i => Op.mapHom φ (A k i) := by simp [Op.null]
  simp only [graph_matMap, matGraph, this]; congr 1; funext a b; cases b
  exacts [rfl, by dsimp only [Sum.elim_inr]; split <;> simp only [map_neg, _root_.map_one, map_zero]]

theorem map_range (φ : Hom L L') : φ (matMap M).range = (matMap (M.map (Op.mapHom φ))).range := by
  simp only [Lin.Map.range, Lin.Map.image, Hom.map_relImage, map_matGraph, Lax.map_top]

theorem matMap_mul (N : Matrix β γ (Op L)) : matMap (M * N) = (matMap M).comp (matMap N) := by
  ext; simp [Matrix.mul_apply]; exact Finset.sum_comm

@[simp] theorem matMap_one [DecidableEq α] : matMap (1 : Matrix α α (Op L)) = 1 := by ext; simp [Matrix.one_apply, DFunLike.ite_apply]

theorem matMap_single [DecidableEq β] (b v a) : matMap M (Pi.single b v) a = M a b v := by simp [Pi.single_apply, apply_ite]

theorem matMap_injective : Injective (matMap : Matrix α β (Op L) → _) := fun M N h => by
  classical
  ext; rw [← matMap_single, h, matMap_single]

theorem exists_matMap {P : Class L} {f : L.Map β α} (h : P.HasMap f) : ∃ M, matMap M = f ∧ ∀ a b, P (M a b).graph := by
  classical
  obtain ⟨A, e⟩ := Op.exists_matrix (Γ := f.graph) (by simp) (by simp)
  obtain rfl : matMap (.of A) = f := by ext v a; exact (e v (f v)).1 (by simp) a
  refine ⟨_, rfl, fun a b => ?_⟩
  rw [← graph_asEnd, show asEnd (Matrix.of A a b) = (Lin.Map.ofMat (.pull fun _ => a)).comp ((matMap (.of A)).comp (.ofMat (.of fun x j => if j = b then x () else 0))) by
    ext; simp [apply_ite]]
  exact (Class.HasMap.ofMat _).comp (h.comp (.ofMat _))

theorem opImage_eq : opImage M = (matMap M).range := by
  have h := Classical.epsilon_spec (p := fun X : L.Sub α => ∀ w, w ∈ X ↔ ∃ v : β → L.M, ∀ a, ∑ b, M a b (v b) = w a) ⟨(matMap M).range, by simp [funext_iff]⟩
  ext w; exact (h w).trans (by simp [funext_iff])

def kron {n : ℕ} (M : Fin n → Matrix α α R) : Matrix (Fin n → α) (Fin n → α) R := .of fun r c => (List.ofFn fun j => M j (r j) (c j)).prod

omit [Fintype α] in
theorem kron_map {n : ℕ} (M : Fin n → Matrix α α R) (f : R →+* S) : (kron M).map f = kron fun j => (M j).map f := by
  ext; simp [kron, map_list_prod, comp_def]

omit [Fintype α] in
theorem kron_succ {n : ℕ} (M : Fin (n + 1) → Matrix α α R) (r c) : kron M r c = M 0 (r 0) (c 0) * kron (M ·.succ) (Fin.tail r) (Fin.tail c) := by
  simp [kron, Fin.tail]

structure AreUnits [DecidableEq α] (U : α → α → R) : Prop where
  sum : ∑ a, U a a = 1
  mul (a b c d) : U a b * U c d = if b = c then U a d else 0

theorem AreUnits.map [DecidableEq α] {U : α → α → R} (h : AreUnits U) (f : R →+* S) : AreUnits fun a b => f (U a b) :=
  ⟨by rw [← map_sum, h.sum, _root_.map_one], by simp [← map_mul, h.mul, apply_ite f]⟩

def packed (U : α → α → R) (M : Matrix α α R) : R := ∑ a, ∑ b, M a b * U a b

theorem map_packed (U : α → α → R) (M) (f : R →+* S) : f (packed U M) = packed (fun a b => f (U a b)) (M.map f) := by simp [packed]

section
variable [Ranked L] [Ranked L']

def marking₂ : ℝ := rk (matMap M).range

theorem matrixRank_nonneg : 0 ≤ marking₂ M := rk_nonneg _

theorem rk_null_add_matrixRank : rk (Op.null fun a b => M a b) + marking₂ M = Nat.card β := by
  rw [← (matMap M).rk_ker_add_range]; congr 2; ext; simp [funext_iff]

theorem matrixRank_le_card : marking₂ M ≤ Nat.card β := by rw [← rk_null_add_matrixRank M]; simp

@[simp] theorem matrixRank_one [DecidableEq α] : marking₂ (1 : Matrix α α (Op L)) = Nat.card α := by simp [marking₂]

theorem matrixRank_mul_le (A : Matrix γ α (Op L)) (B : Matrix β δ (Op L)) : marking₂ (A * M * B) ≤ marking₂ M := by
  simp only [marking₂, matMap_mul, Lin.Map.range, Lin.Map.image_comp]
  exact (Lin.Map.rk_image_le ..).trans (rk_mono (Lin.Map.image_mono _ le_top))

theorem matrixRank_submatrix_le (f : γ → α) (g : δ → β) : marking₂ (M.submatrix f g) ≤ marking₂ M := by
  classical
  convert matrixRank_mul_le M (.submatrix 1 f id) (.submatrix 1 id g)
  ext : 1; simp [Matrix.mul_apply, Matrix.one_apply]

theorem matrixRank_submatrix_of_surjective {f : γ → α} {g : δ → β} (h : Surjective f) (k : Surjective g) : marking₂ (M.submatrix f g) = marking₂ M :=
  (matrixRank_submatrix_le ..).antisymm (by simpa [comp_surjInv] using matrixRank_submatrix_le (M.submatrix f g) (surjInv h) (surjInv k))

theorem matrixRank_nonpos_iff_eq_zero {M : Matrix α β (Op L)} : marking₂ M ≤ 0 ↔ M = 0 := by
  rw [(matrixRank_nonneg M).ge_iff_eq', marking₂, rk_eq_zero, ← matMap_injective.eq_iff, eq_bot_iff, Lin.Map.image_le_iff]
  simp [SetLike.le_def, Lin.Map.ext_iff, funext_iff]

def copies (γ : Type) [DecidableEq γ] (M : Matrix α β R) : Matrix (γ × α) (γ × β) R := .of fun p q => if p.1 = q.1 then M p.2 q.2 else 0

omit [Fintype α] [Fintype β] [Fintype γ] in
theorem copies_map [DecidableEq γ] (M : Matrix α β R) (f : R →+* S) : (copies γ M).map f = copies γ (M.map f) := by ext; simp [copies, apply_ite f]

theorem matrixRank_copies [DecidableEq γ] : marking₂ (copies γ M) = Nat.card γ * marking₂ M := by
  rw [marking₂, marking₂, ← rk_right, ← Lin.Map.image_right, right_top]; congr 2
  ext; simp [copies, Fintype.sum_prod_type, DFunLike.ite_apply]

theorem matrixRank_single_eq_norm (x : Op L) : marking₂ (.of fun _ _ : Unit => x) = ‖x‖ := by rw [← rk_asEnd, marking₂]; congr 2; ext; simp

theorem matrixRank_map (φ : Emb L L') : marking₂ (M.map (Op.mapHom φ.toHom)) = marking₂ M := by rw [marking₂, ← map_range]; exact φ.rk_eq _

theorem AreUnits.matrixRank_eq [DecidableEq α] {U : α → α → Op L} (h : AreUnits U) {M : Matrix α α (Op L)} (c : ∀ a b x y, Commute (U a b) (M x y)) :
    marking₂ M = Nat.card α * ‖packed U M‖ := by
  let F : Matrix α α (Op L) := .of fun a b => U b a
  have sq : F * F = 1 := by ext a b : 1; by_cases e : a = b <;> simp [F, Matrix.mul_apply, h.mul, h.sum, Matrix.one_apply, e]
  have e : F * M * F = (copies α (.of fun _ _ : Unit => packed U M)).submatrix (·, ()) (·, ()) := by
    ext a b : 1
    simp [F, copies, packed, Matrix.mul_apply, Finset.sum_mul, (c ..).eq, mul_assoc, h.mul]; rw [Finset.sum_comm]
  have s : Surjective fun a : α => (a, ()) := fun p => ⟨p.1, rfl⟩
  rw [← matrixRank_single_eq_norm, ← matrixRank_copies, ← matrixRank_submatrix_of_surjective (copies α _) s s, ← e]
  refine le_antisymm (le_of_eq_of_le ?_ (matrixRank_mul_le _ F F)) (matrixRank_mul_le ..)
  rw [← mul_assoc, ← mul_assoc, sq, mul_assoc, sq, one_mul, mul_one]

theorem exists_ultraHom {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Ranked (K i)] (Λ : Ultra 𝒰 K L) : ∃ f : (∀ i, Op (K i)) →+* Op L,
    ∀ {α : Type} [Fintype α] (M : Matrix α α _), Tendsto (fun i => marking₂ (M.map (Pi.evalRingHom (fun i => Op (K i)) i))) 𝒰 (𝓝 (marking₂ (M.map f))) := by
  have (x : ∀ i, Op (K i)) : ∃ y : Op (.product K), ∀ i, Op.mapHom (term i) y = x i := by
    have e {X Y : (Lin.product K).Sub Unit} (h : ∀ i, term i X = term i Y) : X = Y := by rw [← family_term X]; simp only [h, family_term]
    obtain ⟨y, h⟩ := (Op.exists_graph (Γ := family fun i => (x i).graph)).2 ⟨e (by simp), e (by simp)⟩
    exact ⟨y, fun i => Op.graph_inj.1 (by simp [h])⟩
  let e := RingEquiv.ofBijective (RingHom.pi fun i => Op.mapHom (term (L := K) i)) ⟨fun x y h => Op.graph_inj.1 (by
    rw [← family_term x.graph, ← family_term y.graph]; congr 1; funext i; simpa using congr(($h i).graph)), fun x => (this x).imp fun _ => funext⟩
  let φ : Hom (.product K) L := .mk' (fun X => Λ.lim (term · X)) (by simp) (by simp) (by simp)
  refine ⟨(Op.mapHom φ).comp e.symm, fun M => ?_⟩
  rw [RingHom.coe_comp, ← Matrix.map_map, marking₂, ← map_range]
  refine (Λ.tendsto_rk _).congr fun i => ?_
  rw [map_range, marking₂]; congr 3; ext a b : 1; exact congrFun (e.apply_symm_apply (M a b)) i

end

theorem on_kron [Sited L] {T : Set Site} {n : ℕ} {M : Fin n → Matrix α α (Op L)} (h : ∀ j a b, On T (M j a b).graph) (r c) : On T (kron M r c).graph := by
  refine List.prod_induction (fun x : Op L => On T x.graph) (fun a b x y => ?_) ?_ (by simp [h])
  · rw [Op.graph_mul]; exact (On T).relComp x y
  · rw [Op.graph_one]; exact (On T).relOfMat

theorem matrixRank_kronecker_eq_prod [Tensor L] {n : ℕ} {T : Fin n → Set Site} (d : Pairwise (Disjoint on T)) {M : Fin n → Matrix α α (Op L)}
    (h : ∀ j a b, On (T j) (M j a b).graph) : marking₂ (kron M) = ∏ j, marking₂ (M j) := by
  classical
  induction n with
  | zero => rw [show kron M = 1 by ext a b : 1; simp [kron, Matrix.one_apply, Subsingleton.elim a b]]; simp
  | succ n ih =>
    have s := (Fin.consEquiv fun _ : Fin (n + 1) => α).surjective
    rw [Fin.prod_univ_succ, ← ih (d.comp_of_injective (Fin.succ_injective _)) (h ·.succ), ← matrixRank_submatrix_of_surjective (kron M) s s]
    refine Eq.trans ?_ (RankTwoForms.Eigen.rk_kron ⟨T 0, hasMap_matMap (h 0), hasMap_matMap (on_kron fun j a b => On.mono (h ..) (d j.succ_ne_zero).subset_compl_right)⟩)
    rw [marking₂]; congr 2; ext; simp [RankTwoForms.Eigen.kron, kron_succ, Fintype.sum_prod_type, Fin.consEquiv]

end SteinbergRankThree.Isogeny.World
