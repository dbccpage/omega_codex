import Gln.GaussianModel.Varieties.Pascal.BasicFormula
import Gln.GaussianModel.Varieties.Pascal.LargePlaceTypeLimit

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology GaussianCohomology Setting Ground Matrix Function
open RankTwoForms.Planes (Width Frame Adm Entries)
open scoped Kronecker GaussianCohomology.Neumann

variable {α β J C Λ I : Type} [Fintype α] [Fintype β] [Finite J] [Fintype Λ] [DecidableEq Λ] [Fintype I] [DecidableEq I]

def kron {n : Λ → ℕ} (a : ∀ l, Matrix (Fin (n l)) (Fin (n l)) Qbar) : Matrix (∀ l, Fin (n l)) (∀ l, Fin (n l)) Qbar := .of fun p q => ∏ l, a l (p l) (q l)

theorem kron_one {n : Λ → ℕ} : kron (n := n) 1 = 1 := by ext; simp [kron, one_apply, Finset.prod_boole, funext_iff]

theorem jet_eq (n : Λ → ℕ) (s : Λ × Qbar × ℝ) : Line.jet n s = kron (Pi.mulSingle s.1 (Line.rem _ s.2.1 s.2.2)) :=
  congrArg kron (funext fun l => by obtain rfl | h := eq_or_ne l s.1 <;> simp [*])

theorem exists_kron {S : Type} [Ring S] [Algebra Qbar S] {n : ℕ} (ψ : Λ → Matrix (Fin n) (Fin n) Qbar →ₐ[Qbar] S) (c : Pairwise fun i j => ∀ a b, Commute (ψ i a) (ψ j b)) :
    ∃ θ : Matrix (Λ → Fin n) (Λ → Fin n) Qbar →ₐ[Qbar] S, (∀ l a, θ (kron (Pi.mulSingle l a)) = ψ l a) ∧ ∀ x, (∀ l a, Commute x (ψ l a)) → ∀ a, Commute x (θ a) := by
  let μ := MonoidHom.noncommPiCoprod (ψ · |>.toMonoidHom) c
  have one l a : μ (Pi.mulSingle l a) = ψ l a := MonoidHom.noncommPiCoprod_mulSingle ..
  have up a l x : μ (update a l x) = μ (update a l 1) * ψ l x := by rw [← one, ← map_mul]; congr; ext1 k; obtain rfl | h := eq_or_ne k l <;> simp [*]
  let m := MultilinearMap.mk' (R := Qbar) μ (fun a l x y => by rw [up, up a l x, up a l y, map_add, mul_add]) fun a l c x => by rw [up, up a l x, map_smul, mul_smul_comm]
  let θ : Matrix (Λ → Fin n) (Λ → Fin n) Qbar →ₗ[Qbar] S := liftLinear Qbar fun p q => LinearMap.toSpanSingleton _ _ (μ fun l => single (p l) (q l) 1)
  have e a : θ (kron a) = μ a := by
    have : a = fun l => ∑ p, ∑ q, a l p q • single p q 1 := by ext1; simpa using matrix_eq_sum_single _
    conv_rhs => change m a; rw [this]; simp only [m.map_sum, m.map_smul_univ]
    exact liftLinear_apply ..
  have unit (p q : Λ → Fin n) : single p q 1 = kron fun l => single (p l) (q l) 1 := by ext; simp [kron, single_apply, Finset.prod_boole, funext_iff, forall_and]
  refine ⟨.ofLinearMap θ (by rw [← kron_one, e, map_one]) (θ.map_mul_iff.2 ?_), fun l a => (e _).trans (one l a), fun x h a => ?_⟩
  swap
  · change Commute x (θ a); rw [liftLinear_apply]
    exact .sum_right _ _ _ fun _ _ => .sum_right _ _ _ fun _ _ => .smul_right (MonoidHom.commute_noncommPiCoprod _ h _) _
  have mul (a b : Λ → Matrix (Fin n) (Fin n) Qbar) : kron a * kron b = kron (a * b) := by ext; simp [kron, mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  refine Matrix.ext_linearMap _ fun _ _ => LinearMap.ext_ring (Matrix.ext_linearMap _ fun _ _ => LinearMap.ext_ring ?_)
  simp [unit, mul, e]

theorem mrank_comp {S : Type} [Ring S] [Norm S] [Neumann S] [Nonempty I] (A : Matrix α β (Matrix I I S)) : mrank (Matrix.comp _ _ _ _ _ A) = Fintype.card I * mrank A := by
  have : IsMatrixRank (A := Matrix I I S) fun _ _ _ _ A => mrank (Matrix.comp _ _ _ _ _ A) := by
    have mul {α β γ : Type} [Fintype β] (a : Matrix α β (Matrix I I S)) (b : Matrix β γ _) : Matrix.comp _ _ _ _ _ (a * b) = Matrix.comp _ _ _ _ _ a * Matrix.comp _ _ _ _ _ b := by
      ext; exact (Matrix.sum_apply ..).trans (Fintype.sum_prod_type' ..).symm
    refine ⟨fun a b c => by erw [mul, mul]; exact (mrank_mul_le_left ..).trans (mrank_mul_le_right ..), fun a b => ?_⟩
    rw [← mrank_fromBlocks, ← mrank_submatrix (fromBlocks _ _ _ _) (Equiv.sumProdDistrib _ _ I) (Equiv.sumProdDistrib _ _ I)]; congr 1; ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> rfl
  exact (this.eq A).trans (congrArg (· * _) ((congrArg mrank Matrix.comp_one).trans (by simp)))

theorem mrank_commuting {S T : Type} [Ring S] [Norm S] [Neumann S] [Algebra Qbar S] [Ring T] [Norm T] [Neumann T] [Algebra Qbar T] [Nonempty I] (ρ : S →ₐ[Qbar] T)
    (θ : Matrix I I Qbar →ₐ[Qbar] T) (comm : ∀ x a, Commute (ρ x) (θ a)) (A : Matrix α β (J ⊕ C)) (t : J → Matrix I I Qbar) (y : C → S) :
    mrank (.of fun (p : α × I) (q : β × I) => (A p.1 q.1).elim (fun j => algebraMap Qbar S (t j p.2 q.2)) fun c => if p.2 = q.2 then y c else 0) =
      Fintype.card I * mrank (A.map (Sum.elim (θ <| t ·) (ρ <| y ·))) := by
  let Φ := (Algebra.TensorProduct.lift ρ θ comm).comp (matrixEquivTensor I Qbar S).toAlgHom
  have e (x : S) a : Φ (x • a.map (algebraMap Qbar S)) = ρ x * θ a := by
    rw [← matrixEquivTensor_apply_symm]; simp [Φ, -matrixEquivTensor_apply_symm, -matrixEquivTensor_apply]
  have := mrank_comp (A.map (Sum.elim (fun j => (t j).map (algebraMap Qbar S)) fun c => y c • 1))
  rw [← mrank_map (A.map _) Φ] at this
  convert this using 3 <;> ext p q <;> simp only [Matrix.comp_apply, map_apply, of_apply]
  · cases A p.1 q.1 <;> simp [one_apply]
  obtain j | c := A p q; exacts [by simpa using (e 1 (t j)).symm, by simpa using (e (y c) 1).symm]

variable [Ground] (A : Matrix α β (J ⊕ C)) (s : J → Λ × Qbar × ℝ)

theorem exists_copy (e) : ∃ ρ : F →ₐ[Qbar] F, ∀ x, graphIn (ρ x) = along e (graphIn x) := by
  have (x : F) : ∃ y, ∀ᶠ g in agreeing e, y = g • x := let ⟨g, h⟩ := (eventually_along e (graphIn x)).exists
    ⟨g • x, (eventually_along e (graphIn x)).mono fun _ k => graphIn_injective (by rw [graphIn_smul, graphIn_smul, ← h, k])⟩
  choose f h using this
  have c r : f (algebraMap Qbar F r) = algebraMap _ _ r := (h _).exists.elim fun g e => e.trans <| graphIn_injective <| by
    rw [graphIn_smul, ← graph_toOps, AlgHomClass.commutes, toMap_algebraMap (anyFrame _ (.N τ)), On.fixed (Frame.on_scalar _ (.const r)) (by simp)]
  refine ⟨⟨.mk' ⟨⟨f, by simpa using c 1⟩, fun x y => ?_⟩ fun x y => ?_, c⟩, fun x => ?_⟩
  · obtain ⟨g, a, b, c⟩ := ((h x).and ((h y).and (h (x * y)))).exists; simp [a, b, c]
  · obtain ⟨g, a, b, c⟩ := ((h x).and ((h y).and (h (x + y)))).exists; simp [a, b, c]
  obtain ⟨g, a, b⟩ := ((h x).and (eventually_along e (graphIn x))).exists; rw [b, ← graphIn_smul, ← a]; rfl

theorem exists_rows {n M} (𝔉 : Frame matrices M) (d) : ∃ ψ : Matrix (Fin n) (Fin n) Qbar →ₐ[Qbar] Ops, ∀ a, toMap (ψ a) = packing 𝔉 d aᵀ := by
  choose f e using fun a : Matrix (Fin n) (Fin n) Qbar => toMap.surjective (packing 𝔉 d aᵀ)
  refine ⟨⟨.mk' ⟨⟨f, toMap.injective (by simp [e])⟩, fun _ _ => toMap.injective (by simp [e])⟩ fun _ _ => toMap.injective (by simp [e]),
    fun c => toMap.injective ((e _).trans ?_)⟩, e⟩
  rw [toMap_algebraMap 𝔉, ← packing_smul _ d]; simp [Algebra.algebraMap_eq_smul_one]

theorem mrank_stage (y : C → R) {n : ℕ} (pos : 0 < n) :
    mrank (.of fun (p : α × (Λ → Fin n)) (q : β × (Λ → Fin n)) =>
      (A p.1 q.1).elim (fun j => algebraMap Qbar R (Line.jet _ (s j) p.2 q.2)) fun c => if p.2 = q.2 then y c else 0) / n ^ Fintype.card Λ =
    formRank A (fun j => name (s j).1) (finiteLine matrices n <| markOf s ·) (graphIn <| y ·) := by
  have := Fin.pos_iff_nonempty.1 pos
  obtain ⟨M, _, -, d⟩ := exists_width τ one_pos; specialize d n pos
  choose 𝔉 sites _ using fun j : Site => exists_along_frame (anyFrame matrices M) (part j)
  choose ψ rows using fun l : Λ => exists_rows (𝔉 (name l)) d
  have lie l a : On (.range (part (name l))) (toMap (ψ l a)).graph := by rw [rows]; exact On.mono (on_packing _ d _) (sites _)
  have comm {x y : Ops} (h : Indep (toMap x).graph (toMap y).graph) : Commute x y := toMap.injective (by rw [toMap_mul, toMap_mul]; exact commute_diag h)
  obtain ⟨θ, leg, central⟩ := exists_kron ψ fun i j n a b => comm (On.indep (lie i a) (lie j b) (disjoint_legs (name.injective.ne n)))
  obtain ⟨ρ, copy⟩ : ∃ ρ : R →ₐ[Qbar] Ops, ∀ x, (toMap (ρ x)).graph = base (graphIn x) := by
    obtain ⟨ρ, copy⟩ := exists_copy (part none)
    refine ⟨(AlgHom.ofClass toOps).comp (ρ.comp (AlgHom.ofClass Setting.const)), fun x => ?_⟩
    simp only [AlgHom.comp_apply, AlgHom.coe_ofClass, graph_toOps, copy, graphIn_const]
  rw [mrank_commuting ρ θ (fun x => central _ fun l a => comm (On.indep (by rw [copy]; exact on_along) (lie l a) (disjoint_part (k := none) (by simp)))) A (Line.jet _ <| s ·),
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_div_cancel_left₀ _ (by positivity), mrank_eq_relRank]
  trans formRank A (fun j => name (s j).1) (fun j => packed (packing (𝔉 (name (s j.1).1)) d) (markOf s j)) fun c => base (graphIn (y c))
  · have o k m : On (.range (part (some k))) (packed (packing (𝔉 k) d) m) := On.mono (Class.HasMap.preimage (on_packing _ d _) (Class.bot _)) (sites k)
    rw [← relRank_eq A _ _ _ (.range <| part ·) (T := .range (part none)) disjoint_legs (fun _ => o _ _)
      (fun _ => On.compl (o _ _) (disjoint_part (by simp))) fun _ _ _ _ => on_along]
    refine congrArg relRank (funext₂ fun p q => ?_); simp only [map_apply]; cases A p q <;> simp only [Sum.elim_inl, Sum.elim_inr, jet_eq, leg, rows, copy]
    simp only [transpose_rem, packed, markOf, check, cond, Option.elim, matrixOf_one_sub, map_sub, map_one]
    apply graph_eq_idem <;> rw [← map_mul, remainder_mul]
  rw [formRank_along]; exact (formRank_alike A (graphIn <| y ·) name (s · |>.1) (markOf s) fun l => alike_finiteLine (𝔉 (name l)) pos d :)

omit [Ground] in
theorem kron_single {n : Λ → ℕ} (k c) (p q : ∀ l, Fin (n l)) : kron (Pi.mulSingle k c) p q = if ∀ l ≠ k, p l = q l then c (p k) (q k) else 0 := by
  rw [kron, of_apply, Fintype.prod_eq_mul_prod_compl k, Finset.prod_congr rfl (g := fun l => if p l = q l then 1 else 0) (by simp +contextual [one_apply])]
  simp [Finset.prod_boole]

section
variable {M : Λ → Width τ} (P : Legs fun i l => M l i) (k : Λ)

def onLeg (a : ∀ i, Matrix (Fin (M k i)) (Fin (M k i)) Qbar) (i) : Matrix (Fin (P.width i)) (Fin (P.width i)) Qbar :=
  (1 ⊗ₖ kron (Pi.mulSingle k (a i))).reindex (P.equiv i) (P.equiv i)

theorem adm_onLeg {a} (h : Entries Adm a) : Entries Adm (onLeg P k a) := .submatrix (Entries.one.kronecker (fun y m => by
  obtain e | e := Ultrafilter.eventually_or.1 (m.mono (q := fun i => (∃ u v, a i u v = y i) ∨ 0 = y i) fun i ⟨u, v, e⟩ => by rw [kron_single] at e; grind)
  exacts [h e, (Adm.const 0).congr e]) fun _ _ => Adm.mul) _ _

theorem exists_swap (𝔊 : Frame matrices (M k)) (apart : Disjoint P.frame.sites 𝔊.sites) : ∃ w : L.Map Unit Unit, (Neutral ⊓ On (P.frame.sites ∪ 𝔊.sites)).HasMap w ∧ w * w = 1 ∧
    (∀ {a}, Entries Adm a → w * P.frame.act (onLeg P k a) = 𝔊.act a * w) ∧ ∀ l ≠ k, ∀ {a}, Entries Adm a → Commute w (P.frame.act (onLeg P l a)) := by
  obtain ⟨H⟩ := nonempty_joint P.frame 𝔊 apart
  let σ i (p : Fin (P.width i) × Fin (M k i)) := (P.equiv i (((P.equiv i).symm p.1).1, update ((P.equiv i).symm p.1).2 k p.2), ((P.equiv i).symm p.1).2 k)
  have inv i : Involutive (σ i) := by simp [Involutive, σ]
  have perm : Entries Adm fun i => submatrix 1 (σ i) id := Entries.one.submatrix _ _
  have left i (c : Matrix _ (Fin (P.width i) × Fin (M k i)) Qbar) : submatrix 1 (σ i) id * c = c.submatrix (σ i) id := one_submatrix_mul _ (.refl _) _
  have swap {b b' c c'} (hb : Entries Adm b) (hb' : Entries Adm b') (hc : Entries Adm c) (hc' : Entries Adm c') (e : ∀ i, (b i ⊗ₖ c i).submatrix (σ i) (σ i) = b' i ⊗ₖ c' i) :
      (H.act fun i => submatrix 1 (σ i) id) * (P.frame.act b * 𝔊.act c) = P.frame.act b' * 𝔊.act c' * H.act fun i => submatrix 1 (σ i) id := by
    have p := H.mul perm (hb.kronecker hc fun _ _ => Adm.mul)
    rw [← H.kronecker hb hc, ← H.kronecker hb' hc']
    refine p.2.symm.trans (.trans (H.congr p.1 (.of_forall fun i => (left i _).trans ?_)) (H.mul (hb'.kronecker hc' fun _ _ => Adm.mul) perm).2)
    refine .trans ?_ (mul_submatrix_one (inv i).toPerm id _).symm
    erw [← e]; ext u w; exact congrArg _ (inv i w).symm
  have square := (H.mul perm perm).2.symm.trans (.trans (congrArg H.act (funext fun i => by rw [left, submatrix_submatrix, (inv i).comp_self]; simp)) (H.kronecker .one .one))
  refine ⟨_, H.perm σ, by simpa only [RankTwoForms.Planes.Acts.act_one, mul_one] using square, fun h => ?_, fun j ne _ h => ?_⟩
  · simpa [RankTwoForms.Planes.Acts.act_one] using swap (adm_onLeg P k h) .one .one h fun i => by
      ext ⟨p, p'⟩ ⟨q, q'⟩; obtain ⟨p, rfl⟩ := (P.equiv i).surjective p; obtain ⟨q, rfl⟩ := (P.equiv i).surjective q
      simp +contextual [onLeg, σ, kron_single, one_apply, Prod.ext_iff, funext_iff]; grind
  simpa [RankTwoForms.Planes.Acts.act_one, commute_iff_eq] using swap (adm_onLeg P j h) (adm_onLeg P j h) .one .one fun i => by
    ext ⟨p, p'⟩ ⟨q, q'⟩; obtain ⟨p, rfl⟩ := (P.equiv i).surjective p; obtain ⟨q, rfl⟩ := (P.equiv i).surjective q
    have : (p.2 k = q.2 k ∧ ∀ l ≠ j, update p.2 k p' l = update q.2 k q' l) ↔ p' = q' ∧ ∀ l ≠ j, p.2 l = q.2 l := by
      constructor <;> refine fun h => ⟨by simpa using h.2 k ne.symm, fun l n => ?_⟩ <;> have := h.2 l n <;> obtain rfl | n := eq_or_ne l k
      exacts [h.1, by simpa [n] using this, by simpa using h.1, by simpa [n] using this]
    simp [onLeg, σ, kron_single, one_apply, ne, ← ite_and, ← and_assoc, this]

end

theorem relRank_swap {Ω : Lin} [Tensor Ω] {x : Spec L Ω} (exact : Exact (constants L) x) {w : L.Map Unit Unit} (const : Neutral w.graph) (square : w * w = 1)
    {B B' : α → β → _} (conj : ∀ p q, w * B p q = B' p q * w) : (relRank fun p q => x (B p q).graph) = relRank fun p q => x (B' p q).graph := by
  obtain ⟨w', value, ker⟩ := exact.exists_value const
  have le {B B' : α → β → L.Map Unit Unit} (h : ∀ p q, w * B p q = B' p q * w) : (relRank fun p q => x (B' p q).graph) ≤ relRank fun p q => x (B p q).graph :=
    relRank_conj w' (w'.injective_iff.2 (by simpa [w.injective_iff.1 (Involutive.injective (DFunLike.congr_fun square))] using ker)) fun p q _ _ m =>
      ((reduces_of_graph value).prod (reduces_of_graph value)).mapsTo (X := (B p q).graph) (fun z m => by
        rw [Lin.Map.mem_graph] at m ⊢; exact (DFunLike.congr_fun (h p q) _).symm.trans (congrArg w m)) _ m
  exact (le conj).antisymm' (le fun p q => by rw [← mul_one (B' p q), ← square, ← mul_assoc _ w, ← conj, ← mul_assoc, ← mul_assoc, square, one_mul])

theorem relRank_legs {Ω : Lin} [Tensor Ω] (x : Point L Ω) (exact : Exact (constants L) x.toSpec) (y : C → L.Map Unit Unit) {n} (P : Legs n) (ξ : Λ → ℝ)
    (ratio : ∀ l, (Width.N τ).Ratio (n · l) (Real.exp (ξ l))) (off : ∀ p q c, A p q = .inr c → On P.frame.sitesᶜ (y c).graph) :
    (relRank fun p q => x ((A p q).elim (toMap <| P.jet <| s ·) y).graph) =
      formRank A (fun j => name (s j).1) (fun j => x (line matrices (ξ (s j.1).1) (markOf s j))) (fun c => x (y c).graph) := by
  obtain ⟨M, rfl⟩ : ∃ M : Λ → Width τ, n = fun i l => M l i := ⟨fun l => widthOf (fun i => (((P.equiv i).symm ⟨0, P.width.pos i⟩).2 l).pos) (ratio l) (Real.exp_pos _), rfl⟩
  have (l : Λ) : (M l).Linear := ⟨.of_ratio (ratio l)⟩
  obtain ⟨T, le, count, lie⟩ := On.exists_countable_family (S := P.frame.sitesᶜ) (X := fun p : α × β => (A p.1 p.2).elim (fun _ => ⊤) (y · |>.graph))
    fun p => by cases e : A p.1 p.2; exacts [Class.top _, off _ _ _ e]
  replace lie p q c (e : A p q = .inr c) : On T (y c).graph := by simpa [e] using lie (p, q)
  obtain ⟨𝔊, fresh, apart⟩ : ∃ 𝔊 : ∀ l, Frame matrices (M l), (∀ l, Disjoint (T ∪ P.frame.sites) (𝔊 l).sites) ∧ Pairwise fun i j => Disjoint (𝔊 i).sites (𝔊 j).sites := by
    obtain ⟨g, c, d⟩ := GaussianFoundations.exists_copies Λ Set.countable_empty (Set.countable_iUnion fun l => (anyFrame matrices (M l)).finite.countable)
      (count.union P.frame.finite.countable) (by simp)
    have le l := (Frame.sites_move (anyFrame matrices (M l)) (g l)).le.trans (Set.image_mono (Set.subset_iUnion (fun l => (anyFrame matrices (M l)).sites) l))
    exact ⟨_, fun l => (d l).mono_right (le l), fun i j n => (c.pairwise n).mono (le i) (le j)⟩
  simp only [Set.disjoint_union_left] at fresh
  have ker l o t := step_eq_check (𝔊 l) o ((M l).ratio_ceil (clamp_mem t).1)
  let r j i := matrixOf (M (s j).1 i) (remainder (s j).2.1 ⌈clamp (s j).2.2 * M (s j).1 i⌉₊)
  have adm j : Entries Adm (r j) := (ker _ (some _) _).1
  let B (u : Finset Λ) p q := (A p q).elim (fun j => if (s j).1 ∈ u then (𝔊 (s j).1).act (r j) else P.frame.act (onLeg P _ (r j))) y
  have key u : (relRank fun p q => x (B ∅ p q).graph) = relRank fun p q => x (B u p q).graph := by
    induction u using Finset.induction with
    | empty => rfl
    | insert k u new ih =>
      obtain ⟨w, ⟨const, lies⟩, square, move, keep⟩ := exists_swap P k (𝔊 k) (fresh k).2
      refine ih.trans (relRank_swap exact const square fun p q => ?_)
      rcases e : A p q with j | c <;> simp only [B, e, Sum.elim_inl, Sum.elim_inr]
      swap; exact commute_diag (On.indep (lie _ _ _ e) lies (Set.disjoint_union_right.2 ⟨Set.subset_compl_iff_disjoint_right.1 le, (fresh k).1⟩))
      obtain rfl | ne := eq_or_ne (s j).1 k
      · simpa [new] using move (adm j)
      simp only [Finset.mem_insert, ne, false_or]; split
      exacts [commute_diag (On.indep (Frame.on_act _ (adm j)) lies (Set.disjoint_union_right.2 ⟨(fresh _).2.symm, apart ne⟩)), keep _ ne (adm j)]
  trans relRank fun p q => x (B ∅ p q).graph
  · congr! 7 with p q j; simp only [Legs.jet, toMap_rows, jet_eq, Finset.notMem_empty, ↓reduceIte]
    congr; ext i u w; simp [onLeg, r, ← transpose_rem, kron_single, one_apply, eq_comm]
  trans formRank A (fun j => name (s j).1) (fun j => x (step (𝔊 (s j.1).1).toActs (markOf s j))) (fun c => x (y c).graph)
  · rw [key .univ, ← relRank_eq A _ _ _ (fun k => ⋃ l, ⋃ _ : name l = k, (𝔊 l).sites) (T := T) (fun i j n => by
      simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]; rintro _ rfl _ rfl; exact apart (mt (congrArg _) n))
      (fun j => by simpa using x.on (on_step _ _)) (fun j => x.on (On.compl (on_step _ _) (fresh _).1)) fun p q c e => x.on (lie p q c e)]
    congr! 3 with p q; simp only [B]; obtain j | _ := A p q; swap; rfl
    simp only [Sum.elim_inl, Finset.mem_univ, ↓reduceIte, ← map_idem, markOf, cond, ← step_clamp_eq_step _ _ (s j).2.2, (ker ..).2]
    have zero := (ker (s j).1 (some 0) (s j).2.2).1
    have := (𝔊 (s j).1).act_add (ker (s j).1 none (s j).2.2).1 zero
    conv_lhs at this => simp only [check, Option.elim, matrixOf_one_sub, sub_add_cancel, RankTwoForms.Planes.Acts.act_one]
    rw [← sub_eq_of_eq_add this]
    exact congrArg (x ·) (graph_eq_idem ((Frame.toActs _ |>.act_mul zero (adm j)).symm.trans (congrArg _ (funext fun _ => remainder_mul ..)))
      ((Frame.toActs _ |>.act_mul (adm j) zero).symm.trans (congrArg _ (funext fun _ => remainder_mul ..))))
  exact (formRank_alike A (fun c => x (y c).graph) name (s · |>.1) (markOf s) fun l => alike_line_point (𝔊 l) x exact (ξ := ξ l) (ratio l).limUnder_eq :)

end GaussianVarieties.Pascal
