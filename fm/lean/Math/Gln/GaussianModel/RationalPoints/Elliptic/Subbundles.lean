import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.Nullstellensatz
import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.LocalSplitting

noncomputable section
namespace GaussianFoundations.Points
open Module Variety Filter Submodule
variable {k : Type} [Field k] [Ground k] {ι κ μ α X Y Z : Type} [Finite ι] [Finite κ] [Finite μ] [Finite α] [Variety k X] [Variety k Y] [Variety k Z]
  {E E' : X → Submodule k (ι → k)} {F : X → Submodule k (κ → k)}

namespace Subbundle

theorem congr (h : Subbundle E) (e : ∀ p, E p = E' p) : Subbundle E' := funext e ▸ h
@[simp] protected theorem const (A : Submodule k (ι → k)) : Subbundle fun _ : X => A :=
  subbundle_iff_spanned.2 ⟨fun _ _ => rfl, fun _ v m => ⟨_, .const v, fun _ => m, rfl⟩⟩

theorem of_span {β : Type} {u : β → X → ι → k} (h : ∀ b, Homog (u b)) (e : ∀ p, E p = .span k (.range (u · p)))
    (r : ∀ p q, finrank k (E p) = finrank k (E q)) : Subbundle E := subbundle_iff_spanned.2 ⟨r, .of_span h e⟩

protected theorem perp (h : Subbundle E) : Subbundle fun p => perp (E p) :=
  subbundle_iff_spanned.2 ⟨fun p q => by simp only [finrank_perp, h.rank_eq p q], h.spanned.perp h.rank_eq⟩

theorem of_cut {β : Type} {u : β → X → ι → k} (h : ∀ b, Homog (u b)) (e : ∀ p v, v ∈ E p ↔ ∀ b, ∑ᶠ i, v i * u b p i = 0)
    (r : ∀ p q, finrank k (E p) = finrank k (E q)) : Subbundle E := ⟨r, fun n => by
  have := Fintype.ofFinite ι
  obtain ⟨b, n⟩ := not_forall.1 (mt (e ..).2 n)
  exact ⟨u b, h b, fun q => mem_perp.2 fun v m => (finsum_eq_sum_of_fintype _).symm.trans ((e q v).1 m b), n⟩⟩

protected theorem span {u : X → ι → k} (h : Homog u) (n : ∀ p, u p ≠ 0) : Subbundle fun p => k ∙ u p :=
  of_span (fun _ : Unit => h) (by simp) fun p q => by rw [finrank_span_singleton (n p), finrank_span_singleton (n q)]
@[simp] protected theorem line : Subbundle (line (k := k)) := .span (.coord (X := M k) ()) coord_ne_zero
@[simp] protected theorem pencil : Subbundle (pencil (k := k)) := .span (.pen (X := M k) ()) pencil_ne_zero

protected theorem map (h : Subbundle E) (f : Matrix κ ι k) (e : ∀ p, (E p).map (actₗ k f) = F p)
    (r : ∀ p q, finrank k (F p) = finrank k (F q)) : Subbundle F := subbundle_iff_spanned.2 ⟨r, fun p v m => by
  obtain ⟨v, hv, rfl⟩ := (e p).ge m
  obtain ⟨u, h, hu, rfl⟩ := h.spanned p v hv
  exact ⟨_, h.act f, fun q => (e q).le ⟨_, hu q, rfl⟩, rfl⟩⟩

theorem of_preimages (r : ∀ p q, finrank k (E p) = finrank k (E q)) (h : ∀ p, ∀ v ∉ E p, ∃ (κ : Type) (_ : Finite κ) (f : Matrix κ ι k)
    (F : X → Submodule k (κ → k)), Subbundle F ∧ (∀ q, ∀ w ∈ E q, act f w ∈ F q) ∧ act f v ∉ F p) : Subbundle E := ⟨r, fun n => by
  obtain ⟨κ, _, f, F, h, l, n⟩ := h _ _ n
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨u, h, m, n⟩ := h.cut n
  have adj (v : ι → k) w : v ⬝ᵥ act f.transpose w = act f v ⬝ᵥ w := by simp [act_eq_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  refine ⟨_, h.act f.transpose, fun q => mem_perp.2 fun w hw => (adj ..).trans (mem_perp.1 (m q) _ (l q w hw)), ?_⟩
  rw [finsum_eq_sum_of_fintype] at n ⊢; exact (adj ..).trans_ne n⟩

protected theorem inter (h : Subbundle E) (h' : Subbundle F) (f : Matrix κ ι k) (e : ∀ p v, v ∈ E' p ↔ v ∈ E p ∧ act f v ∈ F p)
    (r : ∀ p q, finrank k (E' p) = finrank k (E' q)) : Subbundle E' := of_preimages r fun p v n => by
  obtain n | n := not_and_or.1 (mt (e p v).2 n)
  exacts [⟨ι, ‹_›, scalarMatrixOf k fun x => x, E, h, by simp +contextual [e, n]⟩, ⟨κ, ‹_›, f, F, h', by simp [e, n]⟩]

protected theorem subbundle_directSum (h : Subbundle E) (h' : Subbundle F) : Subbundle fun p => submoduleDirectSum (E p) (F p) :=
  of_preimages (fun p q => by simp [h.rank_eq p q, h'.rank_eq p q]) fun p v n => by
    obtain n | n := not_and_or.1 (mt mem_submoduleDirectSum.2 n)
    exacts [⟨ι, ‹_›, Mat.fst.toK k, E, h, by simp +contextual [n]⟩, ⟨κ, ‹_›, Mat.snd.toK k, F, h', by simp [n]⟩]

protected theorem subbundle_familySum {E : α → X → Submodule k (ι → k)} (h : ∀ a, Subbundle (E a)) : Subbundle fun p => familySum₂ (E · p) := by
  have := Fintype.ofFinite α
  refine of_preimages (fun p q => by simp [fun a => (h a).rank_eq p q]) fun p v n => ?_
  obtain ⟨a, n⟩ := not_forall.1 (mt mem_piSubmodule.2 n)
  exact ⟨ι, ‹_›, (Mat.pull (a, ·)).toK k, E a, h a, by simp +contextual [n]⟩

protected theorem tensor (h : Subbundle E) (h' : Subbundle F) : Subbundle fun p => tensor (E p) (F p) :=
  of_preimages (fun p q => by simp [h.rank_eq p q, h'.rank_eq p q]) fun p v n => by
    simp only [mem_tensor, not_and_or, not_forall] at n
    obtain ⟨a, n⟩ | ⟨a, n⟩ := n
    exacts [⟨ι, ‹_›, (Mat.pull (·, a)).toK k, E, h, by simp +contextual [n]⟩, ⟨κ, ‹_›, (Mat.pull (a, ·)).toK k, F, h', by simp +contextual [n]⟩]

protected theorem ker (h : Subbundle E) (h' : Subbundle F) (f : Matrix κ ι k) (e : ∀ p, (E p).map (actₗ k f) = F p) :
    Subbundle fun p => E p ⊓ LinearMap.ker (actₗ k f) := h.inter (.const ⊥) f (by simp) fun p q => by
  have r p : finrank k (F p) + finrank k ↥(E p ⊓ LinearMap.ker (actₗ k f)) = finrank k (E p) := by
    rw [← ((actₗ k f).domRestrict (E p)).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, e, LinearMap.ker_domRestrict,
      ← finrank_map_subtype_eq (E p), map_comap_subtype]
  have := r p; have := r q; have := h.rank_eq p q; have := h'.rank_eq p q; omega

theorem exists_inverse (h : Subbundle E) {U : X → Matrix ι α k} {d} (hU : ∀ i b, IsForm d (U · i b)) (e : ∀ p v, v ∈ E p ↔ ∃ x, act (U p) x = v)
    (c : Idx X → Fin 2) : ∀ᶠ N in atTop, ∃ (d' : Idx X →₀ ℕ) (A : X → Matrix α ι k), d + d' = uniform X N ∧ (∀ b i, IsForm d' (A · b i)) ∧
      ∀ p, ∀ v ∈ E p, act (U p) (act (A p) v) = chart c p ^ N • v := by
  refine IsForm.nullstellensatz (I := fun e f => ∃ (d' : Idx X →₀ ℕ) (A : X → Matrix α ι k), d + d' = e ∧ (∀ b i, IsForm d' (A · b i)) ∧
    ∀ p, ∀ v ∈ E p, act (U p) (act (A p) v) = f p • v) ?_ ?_ (fun p => ?_) c
  · rintro _ f g ⟨d', A, rfl, hA, a⟩ ⟨_, B, q, hB, b⟩
    obtain rfl := add_left_cancel q
    exact ⟨_, A + B, rfl, fun b i => (hA b i).add (hB b i), by simp +contextual [a, b, add_smul]⟩
  · rintro _ e f g ⟨d', A, rfl, hA, a⟩ hg
    exact ⟨e + d', fun p => g p • A p, by abel, fun b i => hg.mul (hA b i), by simp +contextual [a, smul_smul, mul_comm]⟩
  · obtain ⟨d', δ, G, hδ, n, h⟩ := exists_local_inverse hU (fun q x => (e q _).2 ⟨x, rfl⟩) (fun v => (e p v).1) (h.rank_eq p)
    exact ⟨_, δ, hδ, ⟨d', G, rfl, h⟩, n⟩

theorem exists_split (h : Subbundle E) {u : α → X → ι → k} {d} (hu : ∀ b i, IsForm d (u b · i)) (e : ∀ p, E p = .span k (.range (u · p)))
    (c : Idx X → Fin 2) : ∀ᶠ N in atTop, ∃ (d' : Idx X →₀ ℕ) (A : X → Matrix α ι k), d + d' = uniform X N ∧ (∀ b i, IsForm d' (A · b i)) ∧
      ∀ p, ∀ v ∈ E p, ∑ᶠ b, act (A p) v b • u b p = chart c p ^ N • v := by
  have := Fintype.ofFinite α
  have q p (x : α → k) : act (.of fun i b => u b p i) x = ∑ b, x b • u b p := by ext; simp [act_apply, mul_comm]
  simpa only [q, finsum_eq_sum_of_fintype] using
    h.exists_inverse (U := fun p => .of fun i b => u b p i) (fun i b => hu b i) (by simp [q, e, mem_span_range_iff_exists_fun]) c

theorem exists_projection (h : Subbundle E) (c : Idx X → Fin 2) : ∀ᶠ N in atTop, ∃ π : X → Matrix ι ι k, (∀ a i, IsForm (uniform X N) (π · a i)) ∧
    (∀ p v, act (π p) v ∈ E p) ∧ ∀ p, ∀ v ∈ E p, act (π p) v = chart c p ^ N • v := by
  refine IsForm.nullstellensatz (I := fun d f => ∃ π : X → Matrix ι ι k, (∀ a i, IsForm d (π · a i)) ∧ (∀ p v, act (π p) v ∈ E p) ∧
    ∀ p, ∀ v ∈ E p, act (π p) v = f p • v) ?_ ?_ (fun p => ?_) c
  · rintro d f g ⟨A, hA, m, a⟩ ⟨B, hB, m', b⟩
    exact ⟨A + B, fun b i => (hA b i).add (hB b i), by simp [add_mem, m, m'], by simp +contextual [a, b, add_smul]⟩
  · rintro d e f g ⟨A, hA, m, a⟩ hg
    exact ⟨fun p => g p • A p, fun b i => (hg.mul (hA b i)).cast (add_comm ..), by simp [smul_mem, m], by simp +contextual [a, smul_smul, mul_comm]⟩
  · obtain ⟨d, δ, π, hδ, n, h⟩ := h.spanned.exists_projection h.rank_eq p
    exact ⟨d, δ, hδ, ⟨π, h⟩, n⟩

theorem exists_span (h : Subbundle E) : ∀ᶠ N in atTop, ∃ (n : ℕ) (u : Fin n → X → ι → k),
    (∀ b i, IsForm (uniform X N) (u b · i)) ∧ ∀ p, E p = .span k (.range (u · p)) := by
  classical
  have := Fintype.ofFinite ι
  filter_upwards [eventually_all.2 h.exists_projection] with N H
  choose π hπ m e using H
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin ((Idx X → Fin 2) × ι)
  refine ⟨n, fun b p => act (π (σ.symm b).1 p) (Pi.single (σ.symm b).2 1), fun b i => .act_const (hπ _ i) _, fun p => ?_⟩
  refine le_antisymm (fun v hv => ?_) (span_le.2 (Set.range_subset_iff.2 fun b => m ..))
  obtain ⟨c, one⟩ := exists_chart p
  rw [← one_smul k v, ← one_pow N, ← one, ← e c p v hv, pi_eq_sum_univ' v, act_sum]
  exact sum_mem fun i _ => by rw [act_smul]; exact smul_mem _ _ (subset_span ⟨σ (c, i), by simp [one]⟩)

theorem exists_lift (h : Subbundle E) (h' : Subbundle F) (f : Matrix κ ι k) (e : ∀ p, (E p).map (actₗ k f) = F p) (c : Idx X → Fin 2) :
    ∀ᶠ N in atTop, ∃ A : X → Matrix ι κ k, (∀ i a, IsForm (uniform X N) (A · i a)) ∧ (∀ p v, act (A p) v ∈ E p) ∧
      ∀ p, ∀ v ∈ F p, act f (act (A p) v) = chart c p ^ N • v := by
  obtain ⟨_, n, u, hu, s⟩ := h.exists_span.exists
  let U p := Matrix.of fun i b => u b p i
  have s p v : v ∈ E p ↔ ∃ x, act (U p) x = v := by simp [s, mem_span_range_iff_exists_fun, funext_iff, act_apply, U, mul_comm]
  filter_upwards [h'.exists_inverse (U := fun p => scalarComp f (U p)) (d := uniform X _) (fun a b => by
    have := Fintype.ofFinite ι
    simp only [scalarComp_eq_mul]; exact .sum fun i _ => (hu b i).const_mul _) (by simp [← e, s]) c] with N ⟨d, A, q, hA, a⟩
  exact ⟨fun p => U p * A p, q ▸ IsForm.matrix_mul (A := U) (fun i b => hu b i) hA, by simp [s, act_mul], by simpa [act_mul] using a⟩

theorem exists_coordWord (h : Subbundle E) : ∀ᶠ N in atTop, ∃ (n : ℕ) (f : Fin n → Matrix ι (Idx X × Fin N → Fin 4) k),
    ∀ p, E p = .span k (.range fun b => act (f b) (coordWord p)) := by
  classical
  have := Fintype.ofFinite (Idx X)
  filter_upwards [(tendsto_id.const_mul_atTop' two_pos).eventually h.exists_span] with N ⟨n, u, hu, s⟩
  choose f e using fun b i => (hu b i).exists_coordWord (n := N)
  exact ⟨n, fun b => .of (f b), by simpa [act_eq, ← e]⟩

theorem nonempty_pres {E : X × Y → Submodule k (ι → k)} (h : Subbundle E) : Nonempty (Pres E) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite (Idx X)
  have := Fintype.ofFinite (Idx Y)
  obtain ⟨N, n, u, hu, s⟩ := ((tendsto_id.const_mul_atTop' two_pos).eventually h.perp.exists_span).exists
  have box b i : (u b · i) ∈ span k (.range fun (w : _ × _) p => coordWord (n := N) p.1 w.1 * coordWord (n := N) p.2 w.2) := by
    refine ((hu b i).cast (e := (uniform X (2 * N)).sumElim (uniform Y (2 * N))) (by ext (_ | _) <;> rfl)).mem_of_boxes fun f g hf hg => ?_
    obtain ⟨⟨c, e⟩, c', e'⟩ := And.intro hf.exists_coordWord hg.exists_coordWord
    exact (mem_span_range_iff_exists_fun k).2 ⟨fun w => c w.1 * c' w.2, by
      ext; simp [e, e', Fintype.sum_prod_type, Finset.sum_mul_sum, mul_mul_mul_comm]⟩
  choose c e using fun b i => (mem_span_range_iff_exists_fun k).1 (box b i)
  refine ⟨⟨_, _, _, _, .of fun a i => c a.1.1 i (a.1.2, a.2), .subbundle_familySum fun _ : Fin n => (Subbundle.span ⟨_, IsForm.coordWord⟩ coordWord_ne_zero).perp,
    (Subbundle.span ⟨_, IsForm.coordWord⟩ coordWord_ne_zero).perp, fun p q v => ?_⟩⟩
  rw [← perp_perp (E _), s, mem_perp_span, Set.forall_mem_range, mem_mixed_iff_perp, perp_perp]
  have key b : u b (p, q) ⬝ᵥ v = coordWord p ⬝ᵥ fun w => coordWord q ⬝ᵥ fun w' => ∑ i, c b i (w, w') * v i := by
    simp only [dotProduct, ← congrFun (e b _) (p, q), Finset.sum_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_comm_cycle]; congr! 3; simp; ring
  simp only [key, mem_piSubmodule, mem_perp_span, Set.mem_singleton_iff, forall_eq, act_apply, Matrix.of_apply, smul_eq_mul]
  refine ⟨fun z w m b => ?_, fun z => z _ (mem_span_singleton_self _)⟩
  obtain ⟨t, rfl⟩ := mem_span_singleton.1 m
  simp only [smul_dotProduct]
  exact (dotProduct_smul t ..).trans (by rw [z, smul_zero])

end Subbundle

theorem Subbundle.of_isBundle {E : M k → Submodule k (ι → k)} (h : IsBundle E) : Subbundle E := by
  obtain ⟨r, d, n, A, h, e⟩ := h
  have hA a i := IsForm.eval (u := coord) (IsForm.coord (X := M k) ()) (h a i)
  refine .of_cut (u := fun a p i => (A a i).eval (coord p)) (fun a => ⟨_, hA a⟩) (fun p v => ?_) r
  simp only [e, funext_iff, act, Matrix.map_apply, smul_eq_mul, Pi.zero_apply, mul_comm (v _)]

@[simp] theorem isBundle_iff {E : M k → Submodule k (ι → k)} : IsBundle E ↔ Subbundle E := by
  have := Fintype.ofFinite ι
  refine ⟨.of_isBundle, fun h => ?_⟩
  obtain ⟨N, n, f, s⟩ := h.perp.exists_coordWord.exists
  classical
  have := Fintype.ofFinite (Idx (M k))
  have hom b i : (∑ w, .C (f b i w) * ∏ l, .X (w l) : MvPolynomial (Fin 4) k).IsHomogeneous (∑ _ : Idx (M k) × Fin N, 1) :=
    .sum _ _ _ fun w _ => .C_mul (.prod _ _ _ fun l _ => MvPolynomial.isHomogeneous_X k (w l)) _
  refine ⟨h.rank_eq, ∑ _ : Idx (M k) × Fin N, 1, n, .of fun b i => ∑ w, .C (f b i w) * ∏ l, .X (w l),
    by simpa only [Matrix.of_apply] using hom, fun p v => ?_⟩
  rw [← perp_perp (E _), s, mem_perp_span, Set.forall_mem_range]
  simp [funext_iff, act_apply, dotProduct, coordWord, finprod_eq_prod_of_fintype]

namespace Morphism

@[fun_prop] protected theorem id : Morphism fun p : X => p := ⟨id⟩
@[fun_prop] protected theorem const (q : Y) : Morphism fun _ : X => q := ⟨fun _ => .const _⟩
@[fun_prop] protected theorem comp {ψ : Y → Z} {φ : X → Y} (h : Morphism ψ) (h' : Morphism φ) : Morphism fun p => ψ (φ p) :=
  ⟨fun b => h'.pull (h.pull b)⟩

theorem of_lines {φ : X → Y} (h : ∀ j, Subbundle fun p => line (proj (φ p) j)) : Morphism φ := ⟨fun b => by
  have := Fintype.ofFinite (Idx Y)
  obtain ⟨N, n, f, s⟩ := b.exists_coordWord.exists
  choose u hu m e using fun p j => (h j).spanned p _ (mem_span_singleton_self _)
  choose d hu using hu
  choose t ht using fun p j q => mem_span_singleton.1 (m p j q)
  refine .of_span (u := fun (a : X × Fin n) q => act (f a.2) fun w => ∏ l, u a.1 l.1 q (w l))
    (fun a => .act ⟨_, fun w => .prod fun l _ => hu a.1 l.1 (w l)⟩ _) (fun q => ?_) fun _ _ => b.rank_eq ..
  rw [s]
  refine span_eq_span (Set.range_subset_iff.2 fun b => subset_span ⟨(q, b), ?_⟩) (Set.range_subset_iff.2 fun a => ?_)
  · simp only [e, ← finprod_eq_prod_of_fintype]; rfl
  · rw [SetLike.mem_coe]
    convert smul_mem _ (∏ l : Idx Y × Fin N, t a.1 l.1 q) (subset_span (Set.mem_range_self a.2))
    rw [← act_smul]; congr 1; ext; simp [← ht, coordWord, finprod_eq_prod_of_fintype, Finset.prod_mul_distrib]⟩

theorem of_line {φ : X → M k} (h : Subbundle fun p => line (φ p)) : Morphism φ := of_lines fun _ => h
protected theorem proj (j) : Morphism fun p : X => proj p j := of_line (.span (.coord j) fun _ => coord_ne_zero _)
theorem of_proj {φ : X → Y} (h : ∀ j, Morphism fun p => proj (φ p) j) : Morphism φ := of_lines fun j => (h j).pull .line
@[fun_prop] protected theorem fst {φ : X → Y × Z} (h : Morphism φ) : Morphism fun p => (φ p).1 :=
  of_proj fun j => (Morphism.proj (X := Y × Z) (Sum.inl j)).comp h
@[fun_prop] protected theorem snd {φ : X → Y × Z} (h : Morphism φ) : Morphism fun p => (φ p).2 :=
  of_proj fun j => (Morphism.proj (X := Y × Z) (Sum.inr j)).comp h
@[fun_prop] protected theorem prodMk {φ : X → Y} {ψ : X → Z} (h : Morphism φ) (h' : Morphism ψ) : Morphism fun p => (φ p, ψ p) :=
  of_proj (Sum.rec (fun j => (Morphism.proj j).comp h) fun j => (Morphism.proj j).comp h')
@[fun_prop] protected theorem apply (a : α) : Morphism fun p : α → M k => p a := .proj (X := α → M k) a
@[fun_prop] protected theorem pi {φ : X → α → M k} (h : ∀ a, Morphism (φ · a)) : Morphism fun p a => φ p a := of_proj h

end Morphism

protected theorem Subbundle.comp (h : Subbundle E) (φ : Y → X) (m : Morphism φ := by fun_prop) : Subbundle fun p => E (φ p) := m.pull h

end GaussianFoundations.Points
