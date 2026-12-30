import Gln.GaussianModel.Varieties.CycleClasses.SubspaceProduct
import Gln.GaussianModel.Varieties.CycleClasses.KernelPairing
import Gln.GaussianModel.Varieties.CycleClasses.ProblemProducts

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory TensorProduct Finset
open Omega (rows)

variable {R α β : Type} [OpField R] [Algebra Qbar R] {S T : Blocks} [Fintype α] [Fintype β] {X Y : Variety Qbar} [e : Embedded X S] [e' : Embedded Y T]

theorem sum_mem_map {A B C ι : Type} [CommRing A] [Algebra Qbar A] [CommRing B] [Algebra Qbar B] [CommRing C] [Algebra Qbar C] [Fintype ι] (ψ : A ⊗[Qbar] B ≃ₐ[Qbar] C)
    {V : Submodule Qbar B} (b : Module.Basis ι Qbar V) (I : Ideal A) (v : ι → R ⊗[Qbar] A) :
    ∑ q, (ψ.toLinearMap ∘ₗ (TensorProduct.mk Qbar A B).flip (b q)).lTensor R (v q) ∈ ((I.map (ψ.toAlgHom.comp Algebra.TensorProduct.includeLeft)).restrictScalars Qbar).baseChange R ↔
      ∀ q, v q ∈ (I.restrictScalars Qbar).baseChange R := by
  have k (r) (f : A →ₗ[Qbar] C) (z) : ev r (f.lTensor R z) = f (ev r z) := z.inductionOn (by simp) fun _ _ a b => by simp only [map_add, a, b]
  simp only [mem_baseChange, map_sum, k]
  refine (forall_congr' fun r => ⟨fun h => (forall_sum_mem b).1 fun φ => ?_, fun h => Submodule.sum_mem _ fun q _ => ?_⟩).trans forall_comm
  · have (c) (m : c ∈ I.map (ψ.toAlgHom.comp Algebra.TensorProduct.includeLeft)) : ∀ z, ve φ (z * ψ.symm c) ∈ I := by
      refine Submodule.span_induction ?_ (by simp) (by simp +contextual [mul_add, add_mem]) (fun a _ _ h z => by simpa [mul_assoc] using h (z * ψ.symm a)) m
      rintro _ ⟨a, m, rfl⟩ z
      exact z.inductionOn (fun x y => by simpa using I.smul_of_tower_mem (φ y) (I.mul_mem_left x m)) (by simp +contextual [add_mul, add_mem])
    simpa using this _ h 1
  · simpa [← map_mul] using Ideal.mul_mem_left _ (ψ (1 ⊗ₜ b q)) (Ideal.mem_map_of_mem (ψ.toAlgHom.comp Algebra.TensorProduct.includeLeft) (I := I) (h q))

theorem finite_outer {F} [Zero F] {W : Problem S F α} {W' : Problem T F β} (h : W.Finite) (h' : W'.Finite) : (W.outer W').Finite :=
  (h.image2 _ Set.finite_univ).union (h'.image2 _ Set.finite_univ)

structure Mixes (ψ : S.Ring ⊗[Qbar] T.Ring ≃ₐ[Qbar] (S.prod T).Ring) : Prop where
  left (m : S.Mark) {u : (S.prod T).ι → ℕ} : (∀ k, 0 < u k) →
    ((m.inl T).ideal u).map (S.prod T).reduce = ((m.ideal (u ∘ .inl)).map S.reduce).map (ψ.toAlgHom.comp Algebra.TensorProduct.includeLeft)
  right (m : T.Mark) {u : (S.prod T).ι → ℕ} : (∀ k, 0 < u k) → ((m.inr S).ideal u).map (S.prod T).reduce =
    ((m.ideal (u ∘ .inr)).map T.reduce).map (((Algebra.TensorProduct.comm ..).trans ψ).toAlgHom.comp Algebra.TensorProduct.includeLeft)
  mem {d : (S.prod T).ι → ℤ} (a : S.sections (d ∘ .inl)) (b : T.sections (d ∘ .inr)) : ψ (a.1 ⊗ₜ b.1) ∈ (S.prod T).sections d
  le {d : (S.prod T).ι → ℤ} {V : Submodule Qbar (S.prod T).Ring} : (∀ p q, ψ ((S.basis (d ∘ .inl) p).1 ⊗ₜ (T.basis (d ∘ .inr) q).1) ∈ V) → (S.prod T).sections d ≤ V

variable (X Y) in
theorem exists_mixes : ∃ (ψ : _) (φ : (X.prod Y).A →+ _), Mixes ψ ∧ (∀ p q, φ (e.reduce p ⊗ₜ e'.reduce q) = S.reduce p ⊗ₜ T.reduce q) ∧
    ∀ f, ψ (φ (Embedded.reduce f)) = (S.prod T).reduce f := by
  obtain ⟨i, hi⟩ := exists_ringEquiv X
  obtain ⟨j, hj⟩ := exists_ringEquiv Y
  obtain ⟨k, hk⟩ := exists_ringEquiv (X.prod Y)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : S.Ring ⊗[Qbar] T.Ring ≃ₐ[Qbar] (S.prod T).Ring, ∀ a b, ψ (i a ⊗ₜ j b) = k (a ⊗ₜ b) :=
    ⟨(Algebra.TensorProduct.congr i j).symm.trans k, fun a b => congrArg k ((Algebra.TensorProduct.congr i j).symm_apply_apply (a ⊗ₜ b))⟩
  have sec {X : Variety Qbar} {S} [e : Embedded X S] {i : X.A ≃ₐ[Qbar] S.Ring} (h : ∀ p, i (e.reduce p) = S.reduce p) (d a) : i a ∈ S.sections d ↔ a ∈ X.deg (e.degree d) := by
    simp [e.deg_eq, ← h]
  have zero {u : (S.prod T).ι → ℕ} (pos : ∀ k, 0 < u k) := Blocks.Mark.map_zero pos
  simp only [Blocks.Mark.ideal, Ideal.map_iSup, iSup_eq_bot, Ideal.map_mapₐ] at zero
  refine ⟨ψ, (k.trans ψ.symm).toAddMonoidHom, ⟨fun m u pos => ?_, fun m u pos => ?_, fun {d} a b => ?_, fun {d V} h => k.surjective.forall.2 fun a m => ?_⟩,
    fun p q => ψ.symm_apply_eq.2 (by rw [← hi, ← hj, hψ]; rfl), fun f => (ψ.apply_symm_apply _).trans (hk f)⟩
  · simp only [Blocks.Mark.ideal, Ideal.map_iSup, Ideal.map_mapₐ]
    refine iSup_sum.trans ((sup_eq_left.2 (iSup_le fun _ => (zero pos (.inr _)).trans_le bot_le)).trans (iSup_congr fun a => ?_))
    refine congrArg (fun f : _ →ₐ[Qbar] _ => ((m a).ideal (u (.inl a))).map f) (MvPolynomial.algHom_ext fun v => ?_)
    simpa [← hi, ← hk] using (congrArg k (show e.prodReduce e' (.X ⟨.inl a, v⟩) = _ from MvPolynomial.aeval_X ..)).trans (hψ (e.reduce (.X ⟨a, v⟩)) 1).symm
  · simp only [Blocks.Mark.ideal, Ideal.map_iSup, Ideal.map_mapₐ]
    refine iSup_sum.trans ((sup_eq_right.2 (iSup_le fun _ => (zero pos (.inl _)).trans_le bot_le)).trans (iSup_congr fun a => ?_))
    refine congrArg (fun f : _ →ₐ[Qbar] _ => ((m a).ideal (u (.inr a))).map f) (MvPolynomial.algHom_ext fun v => ?_)
    simpa [← hj, ← hk] using (congrArg k (show e.prodReduce e' (.X ⟨.inr a, v⟩) = _ from MvPolynomial.aeval_X ..)).trans (hψ 1 (e'.reduce (.X ⟨a, v⟩))).symm
  · rw [← i.apply_symm_apply a, ← j.apply_symm_apply b, hψ]
    exact (sec hk ..).2 (Set.mem_of_eq_of_mem ((Algebra.TensorProduct.tmul_mul_tmul (i.symm a) 1 1 (j.symm b)).trans (by rw [mul_one, one_mul])).symm <| (X.prod Y).mul_mem
      ((X.fst Y).map_mem ((sec hi (d ∘ .inl) (i.symm a)).1 (by simp only [i.apply_symm_apply]; exact a.2)))
      ((X.snd Y).map_mem ((sec hj (d ∘ .inr) (j.symm b)).1 (by simp only [j.apply_symm_apply]; exact b.2))) (Prod.ext (add_zero _) (zero_add _)))
  · refine prod_induction ((sec hk ..).1 m) (fun a p b q => ?_) fun _ _ a b => by erw [map_add k]; exact V.add_mem a b
    obtain ⟨x, p⟩ := (S.basis (d ∘ .inl)).mem_submodule_iff'.1 ((sec hi ..).2 p)
    obtain ⟨y, q⟩ := (T.basis (d ∘ .inr)).mem_submodule_iff'.1 ((sec hj ..).2 q)
    simp only [← hψ, p, q, sum_tmul, tmul_sum, map_sum, smul_tmul_smul, map_smul]
    exact V.sum_mem fun q _ => V.sum_mem fun p _ => V.smul_mem _ (h ..)

def mix (ψ : S.Ring ⊗[Qbar] T.Ring ≃ₐ[Qbar] (S.prod T).Ring) {d d'} (z : α × S.Index d → β × T.Index d' → R) (k : α × β) : R ⊗[Qbar] (S.prod T).Ring :=
  ∑ q, ∑ p, z (k.1, p) (k.2, q) ⊗ₜ ψ ((S.basis d p).1 ⊗ₜ (T.basis d' q).1)

theorem Mixes.mem_sols {ψ} (h : Mixes (S := S) (T := T) ψ) {u : (S.prod T).ι → ℕ} (pos : ∀ k, 0 < u k) {W : Problem S R α} {W' : Problem T R β} {d d' z} :
    mix ψ z ∈ sols u (W.outer W') ↔ (∀ q, comb R α d (z · q) ∈ sols (u ∘ .inl) W) ∧ ∀ p, comb R β d' (z p) ∈ sols (u ∘ .inr) W' := by
  simp only [Class.mem_sols, Problem.outer, Set.mem_union, or_imp, forall_and, Set.forall_mem_image2, Set.mem_univ, true_imp_iff, h.left _ pos, h.right _ pos]
  refine and_congr (Iff.trans (forall₃_congr fun c _ b => Iff.trans (iff_of_eq (congrArg (· ∈ _) ?_))
      (sum_mem_map ψ (T.basis d') _ fun q => ∑ a, comb R α d (z · (b, q)) a * c.2 a ⊗ₜ 1)) ⟨fun h q c m => h c m q.1 q.2, fun h c m _ _ => h _ c m⟩)
    (Iff.trans (forall₃_congr fun c _ a => Iff.trans (iff_of_eq (congrArg (· ∈ _) ?_))
      (sum_mem_map _ (S.basis d) _ fun p => ∑ b, comb R β d' (z (a, p)) b * c.2 b ⊗ₜ 1)) ⟨fun h q c m => h c m q.1 q.2, fun h c m _ _ => h _ c m⟩)
  · classical simpa [mix, Fintype.sum_prod_type, ite_tmul, comb_apply, sum_mul] using sum_comm
  · classical simpa [mix, Fintype.sum_prod_type_right, ite_tmul, comb_apply, sum_mul] using (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

omit [Fintype α] [Fintype β] in
theorem Mixes.mem_rows {ψ} (h : Mixes (S := S) (T := T) ψ) {d v} : v ∈ rows (S.prod T) R (α × β) d ↔ ∃ z, mix (d := d ∘ .inl) (d' := d ∘ .inr) ψ z = v := by
  refine ⟨fun m => ?_, fun ⟨z, e⟩ _ _ => e ▸ Submodule.sum_mem _ fun q _ => Submodule.sum_mem _ fun p _ => Submodule.tmul_mem_baseChange_of_mem _ (h.mem ..)⟩
  have k {B ι : Type} [AddCommGroup B] [Module Qbar B] [Fintype ι] (b : ι → B) {A : Submodule Qbar B} (h : ∀ V : Submodule Qbar B, (∀ i, b i ∈ V) → A ≤ V) :
      A.baseChange R ≤ (Marked.combo R b).range := by
    rw [Submodule.baseChange_eq_span, Marked.combo, Fintype.range_linearCombination]
    exact Submodule.span_le.2 (Set.image_subset_iff.2 (h ((Submodule.restrictScalars Qbar (.span R _)).comap (TensorProduct.mk Qbar R B 1)) fun i => Submodule.subset_span ⟨i, rfl⟩))
  choose z e using fun x => k (fun x : _ × _ => ψ ((S.basis (d ∘ .inl) x.2).1 ⊗ₜ (T.basis (d ∘ .inr) x.1).1)) (fun _ l => h.le fun p q => l (q, p)) (m x trivial)
  exact ⟨fun p q => z (p.1, q.1) (q.2, p.2), funext fun k => by rw [← e, Marked.combo_apply, Fintype.sum_prod_type]; rfl⟩

theorem Realises.outer {P : Pairing Qbar R R R} {u : (S.prod T).ι → ℕ} (pos : ∀ k, 0 < u k) {W : Problem S R α} {W' : Problem T R β} (h : W.Finite) (h' : W'.Finite)
    {M : X.Rep R} {M' : Y.Rep R} [Spaced M] [Spaced M'] {ι ι' G b} (r : Realises M (sols (u ∘ .inl) W) ι) (r' : Realises M' (sols (u ∘ .inr) W') ι') (B : P.Boxes M M' G b) :
    ∃ ι, Realises G (sols u ((W.map P.left).outer (W'.map P.right))) ι := by
  obtain ⟨ψ, φ, H, hφ, hψ⟩ := exists_mixes X Y
  obtain ⟨C, hC⟩ := exists_ambient ι ι' B
  let Ψ := Algebra.TensorProduct.map (.id Qbar R) ψ.toAlgHom
  let D := (ψ.toLinearMap.baseChange R).compLeft (α × β) ∘ₗ C
  have key (d : (S.prod T).ι → ℤ) : ∃ J : G.Part (Embedded.degree d) →ₗ[R] _, Injective J ∧ (∀ z, D z.1 = mix (d := d ∘ .inl) (d' := d ∘ .inr) ψ (J z)) ∧
      ∀ z, z ∈ J.range ↔ mix ψ z ∈ sols u ((W.map P.left).outer (W'.map P.right)) := by
    obtain ⟨j, i, a, b⟩ := r.exists_coords (d := d ∘ .inl) rfl
    obtain ⟨j', i', a', b'⟩ := r'.exists_coords (d := d ∘ .inr) rfl
    refine (hC.coords B (g := Embedded.degree d) i i' a a').imp fun J K => ⟨K.1, fun z => funext fun k => (congrArg Ψ (K.2.1 z k)).trans (by simp only [map_sum]; rfl), fun z => ?_⟩
    rw [K.2.2, H.mem_sols pos, show j.range = (sols _ W).comap _ from Submodule.ext b, show j'.range = (sols _ W').comap _ from Submodule.ext b',
      ← show _ = _ from extends_sols P.left _ h _, ← show _ = _ from extends_sols P.right _ h' _]; rfl
  have lev (d) : (Class.level G (Embedded.degree d)).map D = rows _ R _ d ⊓ sols u ((W.map P.left).outer (W'.map P.right)) := by
    obtain ⟨J, -, a, b⟩ := key d
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun z m => ?_) fun v m => ?_
    · rw [Submodule.mem_comap, a ⟨z, m⟩]; exact ⟨H.mem_rows.2 ⟨_, rfl⟩, (b _).1 ⟨_, rfl⟩⟩
    obtain ⟨z, rfl⟩ := H.mem_rows.1 m.1
    obtain ⟨y, rfl⟩ := (b z).2 m.2
    exact ⟨y.1, y.2, a y⟩
  refine ⟨D, .of_parts (fun d z m h => ?_) (fun f z x => ?_) lev⟩
  · obtain ⟨J, inj, a, -⟩ := key d
    refine congrArg Rep.Part.val ((injective_iff_map_eq_zero _).1 inj ⟨z, m⟩ (funext₂ fun p q => (Module.forall_dual_apply_eq_zero_iff Qbar _).1 fun r => ?_))
    obtain ⟨φ, x⟩ := exists_coord (S.basis _) p.2
    obtain ⟨χ, y⟩ := exists_coord (T.basis _) q.2
    simpa [mix, x, y, Finsupp.single_apply] using congr(χ (ev φ (ψ.symm (ev r ($((a ⟨z, m⟩).symm.trans h) (p.1, q.1))))))
  refine (congrArg Ψ (hC.smul B r.smul r'.smul φ hφ _ z x)).trans ((map_mul ..).trans ?_)
  exact congrArg (_ * 1 ⊗ₜ ·) (hψ f)

variable (X Y) in
theorem exists_outer (P : Pairing Qbar R R R) {u : (S.prod T).ι → ℕ} (pos : ∀ k, 0 < u k) {W : Problem S R α} {W' : Problem T R β} (h : W.Finite) (h' : W'.Finite) :
    ∃ b, P.Boxes (rep X (u ∘ .inl) W) (rep Y (u ∘ .inr) W') (rep (X.prod Y) u ((W.map P.left).outer (W'.map P.right))) b :=
  have ⟨f, b⟩ := ((realises_rep X _ h).choose_spec.outer pos h h' (realises_rep Y _ h').choose_spec (boxes P ..)).choose_spec.exists_bijective
    (realises_rep (X.prod Y) u (finite_outer (h.image _) (h'.image _))).choose_spec fun _ => rfl
  ⟨_, (boxes P ..).map (φ := .id ..) (u := f.mod) ⟨f.hom.map_add, f.comm, .of_bijective surjective_id b⟩ (fun _ => rfl) fun _ => rfl⟩

end GaussianVarieties.Class
