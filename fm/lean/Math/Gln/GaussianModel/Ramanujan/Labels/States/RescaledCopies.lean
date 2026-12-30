import Gln.GaussianModel.Ramanujan.Labels.Statement
import Gln.GaussianModel.Ramanujan.Labels.Symbols.GeneralPosition
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.SiteShift

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations Maass Lin.Sub GaussianFoundations.Integers.Criterion
open GaussianFoundations.Laurent (Op)

variable {L : Lin} {ι κ η : Type} [Finite ι] [Finite κ] [Finite η]

theorem image_mul (f g : L.Map ι ι) (X) : (f * g).image X = f.image (g.image X) := Lin.Map.image_comp ..

variable (ι) in
def scalarOp : Op L →+* L.Map ι ι :=
  .mk' ⟨⟨fun z => ((Lin.Map.ofMat (.pull (·, ()))).comp (((opEquiv L z).right ι).comp (.ofMat (.pull Prod.fst)))).copy (fun v i => z (v i))
    fun _ => by simp; rfl, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

@[simp] theorem scalarOp_apply (z : Op L) (v) : scalarOp ι z v = fun i => z (v i) := rfl

def block {I : Type} (f : κ → I) : (I → L.Map ι ι) →+* L.Map (κ × ι) (κ × ι) :=
  .mk' ⟨⟨fun x => .pi fun a => x (f a), by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp

theorem block_apply {I : Type} (f : κ → I) (x : I → L.Map ι ι) : block f x = .pi fun a => x (f a) := rfl

theorem image_block {I : Type} (f : κ → I) (x) (X : κ → L.Sub ι) : (block f x).image (pi X) = pi fun a => (x (f a)).image (X a) := by simp [block_apply]

variable [Tensor L]

theorem rk_block {I κ : Type} [Fintype κ] (f : κ → I) (x : I → L.Map ι ι) : rk (block f x).range = ∑ a, rk (x (f a)).range := by
  rw [← rk_pi, ← image_block, show (pi fun _ : κ => (⊤ : L.Sub ι)) = ⊤ by ext; simp]

theorem exc_pi_pi_eq_sum {κ : Type} [Fintype κ] (X Y : κ → L.Sub ι) : exc (pi X) (pi Y) = ∑ a, exc (X a) (Y a) := by
  simp [excess_eq_rank_sub_rank_inf₂, show pi X ⊓ pi Y = pi fun a => X a ⊓ Y a by ext; simp [forall_and]]

theorem commute_scalarOp {z : Op L} {a : L.Map ι ι} (h : Indep (opEquiv L z).graph a.graph) : Commute (scalarOp ι z) a := Lin.Map.ext fun x => by
  obtain ⟨y, k, e⟩ := mem_map.1 ((map_tens h .fst).le (show (fun p => Sum.elim x (a x) p.2) ∈ _ from mem_tens.2 ⟨by simp, fun _ => Lin.Map.mem_graph.2 rfl⟩))
  have e i : y (.inr (), i) = z (Sum.elim x (a x) i) :=
    (congrFun (Lin.Map.mem_graph.1 ((mem_tens.1 k).1 i)) ()).symm.trans (congrArg z (by simpa using congrFun e ((), i)))
  simpa [e] using (Lin.Map.mem_graph.1 ((mem_tens.1 k).2 (.inr ()))).symm

variable (ι) in
theorem exists_apart {α : Type} [Finite α] (X : α → L.Sub κ) :
    ∃ f : L.Map ι ι →+* L.Map ι ι, ∀ x, rk (f x).range = rk x.range ∧ ∀ a, Indep (f x).graph (X a) := by
  obtain ⟨S, c, o⟩ := exists_on_family X
  obtain ⟨e, d⟩ := exists_missing c
  refine ⟨(shift e).onEnd ι, fun x => ⟨by simpa using (shift e).rk_eq x.range, fun a => ?_⟩⟩
  rw [Hom.onEnd_apply, ← Hom.map_graph]
  exact On.indep (on_shift e (on_univ _)) (o a) (by simpa using d.symm)

variable [Complete L] [IsRich L]

theorem exists_proj {X Y : L.Sub ι} (h : X ⊓ Y = ⊥) : ∃ π : L.Map ι ι, π * π = π ∧ π.range = X ∧ (∀ v ∈ X, π v = v) ∧ ∀ v ∈ Y, π v = 0 := by
  obtain ⟨C, -, l, c⟩ := rich_top.exists_common_compl_ge (Y := fun _ : Unit => X) (D := Y) (fun _ => auxiliaryOperator_top) (fun _ _ => rfl) trivial fun _ => h
  exact ⟨projAlong (c ()), by ext1; simp, by simp [image_projAlong], by simp, fun v m => by simpa using l m⟩

theorem exists_idempotent {t : ℝ} (l : 0 ≤ t) (l' : t ≤ Nat.card ι) : ∃ π : L.Map ι ι, π * π = π ∧ rk π.range = t := by
  obtain ⟨X, -, -, -, e⟩ := rich_top.exists_between (N' := (⊥ : L.Sub ι)) (N := ⊤) (t := t) trivial trivial bot_le (by simpa) (by simpa)
  obtain ⟨π, i, rfl, -⟩ := exists_proj (inf_bot_eq X)
  exact ⟨π, i, e⟩

theorem exists_section (j : L.Map ι κ) (U : L.Sub ι) : ∃ r : L.Map κ ι, (∀ w, r w ∈ U) ∧ ∀ u ∈ U, j (r (j u)) = j u := by
  obtain ⟨C, -, l, zero, full, -⟩ := rich_top.exists_compl_in (X := j.ker) (N := U) auxiliaryOperator_top trivial
  obtain ⟨r, -, g, e⟩ := rich_top.exists_extension (R := (j.graph ⊓ C.comap .fst).relSymm) trivial
    (by rw [← zero]; ext; rw [mem_comap_inr]; simp [Lin.Sub.Rel, relSymm, Lin.Map.mem_graph]; exact fun _ => .rfl)
  refine ⟨r, fun w => ?_, fun u m => ?_⟩
  · obtain ⟨v, h⟩ := mem_map_snd.1 (e.le (x := r w) (by simp))
    exact l (by simp_all [Lin.Sub.Rel, relSymm])
  obtain ⟨a, k, c, n, rfl⟩ := mem_sup.1 (full.ge m)
  have : r (j c) = c := Lin.Map.rel_graph.1 (g (by simpa [relSymm, Lin.Map.mem_graph]))
  simp_all

theorem exists_factor (f g : L.Map ι ι) : ∃ c, rk (f - g * c).range ≤ exc f.range g.range := by
  obtain ⟨r, -, h⟩ := exists_section g ⊤
  refine ⟨r * f, ?_⟩
  rw [← mul_assoc, ← one_sub_mul, Lin.Map.range, image_mul, Lin.Map.rk_image]
  exact excess_mono₃ le_rfl (Lin.Map.image_le_iff.2 fun v m => by simp [h v m])

theorem exists_onto {X Y : L.Sub ι} (l : rk Y ≤ rk X) : ∃ f : L.Map ι ι, f.range = Y ∧ f.image X = Y := by
  obtain ⟨f, -, r, e⟩ := rich_top.exists_general_map (Y := fun _ : Unit => X) (F := Y) (fun _ => auxiliaryOperator_top) trivial
  have := eq_of_le_of_rk_le ((f.image_mono (le_top (a := X))).trans r) (by simp [e (), l])
  exact ⟨f, r.antisymm (this.ge.trans (f.image_mono le_top)), this⟩

variable (L ι) in
theorem exists_rescale {c : ℝ} (pos : 0 < c) : ∃ (n : ℕ) (Ψ : L.Map ι ι →ₙ+* L.Map (Fin n × ι) (Fin n × ι)), ∀ a, rk (Ψ a).range = c * rk a.range := by
  obtain ⟨n, l⟩ := exists_nat_gt c
  have := pos.trans l
  obtain ⟨z, i, r⟩ := exists_idempotent (L := L) (ι := Unit) (t := c / n) (by positivity) (by simp [div_le_one this, l.le])
  obtain ⟨z, rfl⟩ := (opEquiv L).surjective z
  rw [← map_mul, (opEquiv L).injective.eq_iff] at i
  obtain ⟨f, h⟩ := exists_apart ι fun _ : Unit => (opEquiv L z).graph
  have comm (a) := commute_scalarOp ((h a).2 ()).symm
  have mul (a b) : f (a * b) * scalarOp ι z = f a * scalarOp ι z * (f b * scalarOp ι z) := by rw [(comm b).mul_mul_mul_comm, ← map_mul (scalarOp ι), i, map_mul]
  refine ⟨n, ((block id).comp (Pi.constRingHom (Fin n) _)).toNonUnitalRingHom.comp ⟨⟨fun a => f a * scalarOp ι z, mul⟩, by simp, by simp [add_mul]⟩, fun a => ?_⟩
  have e : (f a * scalarOp ι z).range = (f a).range ⊓ (opEquiv L z).range.pow ι := by
    refine le_antisymm (Lin.Map.image_le_iff.2 fun v _ => Lin.Map.mem_preimage.2 ⟨by simp, ?_⟩) fun v m => ?_
    · rw [← (comm a).eq]; exact mem_pow.2 fun i => Lin.Map.mem_image.2 ⟨fun _ => f a v i, trivial, rfl⟩
    obtain ⟨u, -, rfl⟩ := Lin.Map.mem_image.1 m.1
    refine Lin.Map.mem_image.2 ⟨u, trivial, funext fun k => ?_⟩
    obtain ⟨w, -, e⟩ := Lin.Map.mem_image.1 (mem_pow.1 m.2 k)
    rw [← (comm a).eq, Lin.Map.mul_apply, scalarOp_apply]; dsimp only; rw [← congrFun e ()]; exact DFunLike.congr_fun i _
  have ind := (h a).2 ()
  refine (rk_block id fun _ => f a * scalarOp ι z).trans ?_
  rw [e, rk_inf_pow (by unfold Lin.Map.range Lin.Map.image relImage; indep), r, (h a).1]; simp; field_simp

theorem exists_compress {e : L.Map ι ι} (idem : e * e = e) (pos : 0 < rk e.range) :
    ∃ (G : Type) (_ : AddCommMonoid G) (π : G →+ L.Map ι ι →+ Op L) (o : G), (∀ g a, ‖π g a‖ ≤ rk a.range / rk e.range) ∧
      (∀ z g, ∃ g', ∀ a, π g' a = z * π g a) ∧ (∀ y g, ∃ g', ∀ a, π g' a = π g (y * a)) ∧ (∀ g a c, π g (a * (e * c)) = π g a * π o c) ∧
        π o 1 = 1 ∧ ∀ a, ‖π o a‖ = rk (e * a * e).range / rk e.range := by
  obtain ⟨n, Ψ, r⟩ := exists_rescale L ι (inv_pos.2 pos)
  simp only [inv_mul_eq_div] at r
  obtain ⟨i, -, inj, im⟩ := rich_top.exists_map (E := (⊥ : L.Sub Unit)) (F := (Ψ e).range) trivial trivial (by rw [r, div_self pos.ne']; simp)
  rw [← Lin.Map.injective_iff] at inj
  obtain ⟨o, io⟩ : ∃ o : L.Map (Fin n × ι) Unit, ∀ v, i (o v) = Ψ e v := by
    obtain ⟨s, -, h⟩ := exists_section i ⊤
    refine ⟨s.comp (Ψ e), fun v => ?_⟩
    obtain ⟨u, m, k⟩ := Lin.Map.mem_image.1 (im.ge (x := Ψ e v) (by simp))
    simp [← k, h u m]
  have oi (u) : o (i u) = u := inj <| by
    obtain ⟨v, -, k⟩ := Lin.Map.mem_image.1 (im.le (x := i u) (by simp))
    rw [io, ← k, ← Lin.Map.mul_apply, ← map_mul, idem]
  have one (u) : Ψ 1 (i u) = i u := by rw [← oi u, io, ← Lin.Map.mul_apply, ← map_mul, one_mul]
  obtain ⟨π, h⟩ : ∃ π : L.Map (Fin n × ι) Unit →+ L.Map ι ι →+ Op L, ∀ g a, opEquiv L (π g a) = g.comp ((Ψ a).comp i) :=
    ⟨.mk' (fun g => .mk' (fun a => (opEquiv L).symm (g.comp ((Ψ a).comp i))) (by simp [Lin.Map.add_comp, Lin.Map.comp_add]))
      fun _ _ => by ext1; simp [Lin.Map.add_comp], by simp⟩
  refine ⟨_, _, π, o, fun g a => ?_, fun z g => ⟨(opEquiv L z).comp g, fun a => ?_⟩, fun y g => ⟨g.comp (Ψ y), fun a => ?_⟩, fun g a c => ?_, ?_, fun a => ?_⟩
  · rw [← rk_opEquiv, h, ← r]; simp only [Lin.Map.image_comp]
    exact (g.rk_image_le _).trans (rk_mono ((Ψ a).image_mono le_top))
  iterate 4 exact (opEquiv L).injective (by ext1; simp [h, io, oi, one])
  rw [← rk_opEquiv, h, ← r, map_mul, map_mul, ← Lin.Map.ext (f := i.comp o) io, ← i.rk_image_eq _ inj]
  simp [image_mul, (Lin.Map.surjective_iff o).1 fun u => ⟨_, oi u⟩]

variable (L ι) in
theorem spectators_end : HasCommutingMatrixRings (endRank L ι) .univ := fun s ε pos => by
  obtain ⟨m, l⟩ := exists_nat_gt (Nat.card ι / ε)
  obtain ⟨G, _, π, o, le, -, -, mul, one, -⟩ := exists_compress (e := (1 : L.Map (Fin (m + 1)) (Fin (m + 1)))) rfl (by simp; positivity)
  obtain ⟨f, h⟩ := exists_apart Unit fun x : s => x.1.graph
  let φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ →+* L.Map (Fin (m + 1)) (Fin (m + 1)) :=
    .mk' ⟨⟨fun M => .ofMat (.of fun x i => ∑ j, M i j • x j), by ext; simp [Matrix.one_apply]⟩, fun _ _ => by
      ext; simp [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm⟩ fun _ _ => by ext; simp [add_smul, Finset.sum_add_distrib]
  let ψ := (opEquiv L).symm.toRingHom.comp (f.comp ((opEquiv L).toRingHom.comp (.mk' ⟨⟨π o, one⟩, mul o⟩ (map_add (π o)))))
  have e (a) : opEquiv L (ψ a) = f (opEquiv L (π o a)) := (opEquiv L).apply_symm_apply _
  refine ⟨m, (scalarOp ι).comp (ψ.comp φ), fun M => ⟨trivial, fun x i => commute_scalarOp (z := ψ _) (e _ ▸ (h _).2 ⟨x, i⟩)⟩, ?_⟩
  generalize d : (Matrix.single (.last m) (.last m) 1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) = M
  have a : rk (φ M).range ≤ 1 := by
    refine (rk_mono (Lin.Map.image_le_iff.2 fun v _ => ?_)).trans ((rk_map_le (.of fun x i => if .last m = i then x () else 0) (⊤ : L.Sub Unit)).trans (rk_le_one _))
    exact Lin.Map.mem_preimage.2 (mem_map.2 ⟨fun _ => v (.last m), trivial, by simp [φ, RingHom.mk', ← d, Matrix.single_apply, ite_and]⟩)
  have b : (scalarOp ι (ψ (φ M))).range ≤ (opEquiv L (ψ (φ M))).range.pow ι :=
    Lin.Map.image_le_iff.2 fun v _ => Lin.Map.mem_preimage.2 (mem_pow.2 fun i => Lin.Map.mem_image.2 ⟨fun _ => v i, trivial, rfl⟩)
  refine (rk_mono b).trans ?_
  rw [rk_pow, e, (h _).1, rk_opEquiv]; simp only [Lin.Map.image_one, rk_top] at le; grw [le, a]
  rw [div_lt_iff₀ pos] at l; simp; rw [mul_inv_le_iff₀ (by positivity)]; linarith

variable (L) in
theorem spectators_op : HasCommutingMatrixRings (opRank L) .univ := fun s ε pos => by
  obtain ⟨m, φ, c, l⟩ := spectators_end L Unit (s.map (opEquiv L).toEmbedding) ε pos
  exact ⟨m, (opEquiv L).symm.toRingHom.comp φ, fun M => ⟨trivial, fun x i => ((c M).2 _ (Finset.mem_map_of_mem _ i)).map (opEquiv L).symm⟩, l⟩

end RamanujanBound.Labels
