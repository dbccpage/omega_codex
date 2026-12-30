import Gln.GaussianModel.Ramanujan.Laminations.Theta.MapsFromRoots
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Solutions
import Gln.GaussianModel.Ramanujan.Sheaf.SaturatedModules

noncomputable section

namespace RamanujanBound.Variety.RootFrames

open CategoryTheory Limits GrMod Theta Module

variable {k : Type} [Field k] {X Y : Variety k} {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ℕ} {g : X.G} {I : Ideal X.A} {D : Type} [SmallCategory D]
  [Abelian D] (F : X.RootFrames κ ι I Q g) (f : Map Y X) {M M' : Y.Sheaf D} {b : Y.G}

open Classical in
@[simps d e] def system : Theta.System Y (ι × κ) (ι × ι × κ) where
  d := f.deg F.a
  e := f.deg (F.a + F.a + F.a)
  r w v := f.ring ((if w.1 = v.1 then (F.frame v.1).θ w.2 (F.vec v.2) else 0) - if w = v.2 then F.s v.1 else 0)
  mem w v := by
    rw [← map_sub, add_sub_cancel_right]
    exact f.map_mem (sub_mem (ite_mem.2 ⟨fun _ => RootFrame.θ_mem _ _ (RootFrame.v_mem ..), by simp⟩) (ite_mem.2 ⟨fun _ => (F.frame _).s_mem, by simp⟩))

theorem solves_iff {N : Y.Mod} (m : ι × κ → N) : F.Solves f m ↔ ∀ j, ∑ i, (F.system f).r i j • m i = 0 := by
  classical
  refine .symm (Prod.forall.trans (forall₂_congr fun i v => ?_))
  simp only [system, map_sub, sub_smul, Finset.sum_sub_distrib, apply_ite f.ring, map_zero, ite_smul, zero_smul, sub_eq_zero]
  rw [Fintype.sum_prod_type]; simp

abbrev sheaf (M : Y.Sheaf D) : Y.Sheaf D := (F.system f).sheaf M

variable {f}

omit [Fintype ι] in
theorem glues [Finite ι] {N : Y.Mod} (S : Y.SaturatedOn (Y.zeros (I.map f.ring)) N) [X.Homog I] : N.Glues fun i => f.ring (F.s i) :=
  have a : Y.Avoids (Y.zeros (I.map f.ring)) fun i => f.form ⟨_, _, (F.frame i).s_mem⟩ := fun _ z =>
    (F.covers _ (f.le_pt.2 z)).imp fun i => mt (f.mem_pt (F.frame i).s_mem).2
  ⟨fun h => S.cancel a (by simpa using h), fun m => S.glue _ m a⟩

variable [X.Homog I] (S : Y.SaturatedOn (Y.zeros (I.map f.ring)) M.el) (S' : Y.SaturatedOn (Y.zeros (I.map f.ring)) M'.el)

include S in
theorem exists_toRoot : ∃ t : (F.sheaf f M).el →ₗ[Y.A] X.A →+ M.el,
    ∀ m i x, f.ring (F.s i) • t m x = ∑ α, f.ring ((F.frame i).θ α x) • (F.system f).val M (i, α) m := by
  have (m : (F.sheaf f M).el) : ∃ φ : X.A →+ M.el, ∀ i x, f.ring (F.s i) • φ x = ∑ α, f.ring ((F.frame i).θ α x) • (F.system f).val M (i, α) m := by
    induction m using Mod.induction with
    | add m n a b =>
      obtain ⟨φ, a⟩ := a
      obtain ⟨ψ, b⟩ := b
      exact ⟨φ + ψ, by simp [a, b, Finset.sum_add_distrib]⟩
    | mem b m h =>
      obtain ⟨φ, r, e⟩ := F.exists_root (F.glues S) ((F.solves_iff f _).2 ((F.system f).val_sum m)) ((F.system f).val_mem h)
      exact ⟨φ, fun i x => by simp only [← r.expand (F.frame i), ← e]⟩
  choose t h using this
  refine ⟨⟨⟨t, fun m n => ?_⟩, fun y m => ?_⟩, h⟩ <;> refine AddMonoidHom.ext fun x => (F.glues S).ext fun i => ?_
  · simp [h, Finset.sum_add_distrib]
  · simp [h, smul_comm (f.ring _) y, Finset.smul_sum]

def toRoot : (F.sheaf f M).el →ₗ[Y.A] X.A →+ M.el := (F.exists_toRoot S).choose

theorem smul_toRoot (m i x) : f.ring (F.s i) • F.toRoot S m x = ∑ α, f.ring ((F.frame i).θ α x) • (F.system f).val M (i, α) m :=
  (F.exists_toRoot S).choose_spec m i x

theorem toRoot_vec (m v) : F.toRoot S m (F.vec v) = (F.system f).val M v m :=
  (F.glues S).ext fun i => (F.smul_toRoot ..).trans ((F.solves_iff f _).2 ((F.system f).val_sum m) i v)

theorem toRoot_injective : Function.Injective (F.toRoot S) := fun _ _ h => (F.system f).val_ext fun v => by rw [← F.toRoot_vec S, h, toRoot_vec]

theorem toRoot_eq {φ m} (r : f.IsRoot Q M.el g b φ) (e : ∀ v, φ (F.vec v) = (F.system f).val M v m) : F.toRoot S m = φ :=
  AddMonoidHom.ext fun x => (F.glues S).ext fun i => by simp only [smul_toRoot, ← r.expand (F.frame i), ← e]

theorem isRoot_toRoot {m} (h : m ∈ (F.sheaf f M).el.deg b) : f.IsRoot Q M.el g b (F.toRoot S m) := by
  obtain ⟨φ, r, e⟩ := F.exists_root (F.glues S) ((F.solves_iff f _).2 ((F.system f).val_sum m)) ((F.system f).val_mem h)
  rwa [F.toRoot_eq S r e]

theorem exists_of_isRoot {φ} (r : f.IsRoot Q M.el g b φ) : ∃ w, F.toRoot S ((F.sheaf f M).of (FreydMitchellEmbedding D) b w) = φ := by
  obtain ⟨m, h, e⟩ := (F.system f).exists_val (b := b) (fun v => r.mem ((F.frame v.1).v_mem v.2)) ((F.solves_iff f _).1 (F.solves r))
  obtain ⟨w, rfl⟩ := (mem_deg ..).1 h
  exact ⟨w, F.toRoot_eq S r fun v => (e v).symm⟩

theorem toRoot_op (r m x) : F.toRoot S ((F.sheaf f M).op (FreydMitchellEmbedding D) r m) x = M.op (FreydMitchellEmbedding D) r (F.toRoot S m x) :=
  (F.glues S).ext fun i => by rw [← map_smul (M.op (FreydMitchellEmbedding D) r).hom, smul_toRoot, smul_toRoot]; simp only [System.val_op, map_sum, map_smul]

theorem toRoot_map (u : M ⟶ M') (m x) : F.toRoot S' (((F.system f).map u).el m) x = u.el (F.toRoot S m x) :=
  (F.glues S').ext fun i => by rw [← map_smul u.el.hom, smul_toRoot, smul_toRoot]; simp only [System.val_map, map_sum, map_smul]

theorem exists_eval (b) {l x} (h : x ∈ X.deg (Q • l - g)) : ∃ u : (F.sheaf f M).obj b ⟶ M.obj (b + f.deg l),
    ∀ w, M.of (FreydMitchellEmbedding D) _ ((FreydMitchellEmbedding D).map u w) = F.toRoot S ((F.sheaf f M).of (FreydMitchellEmbedding D) b w) x :=
  exists_app (E := F.sheaf f M) (.mk' (fun m => F.toRoot S m x) (by simp)) b _ (fun _ m => (F.isRoot_toRoot S m).mem h) fun r m => F.toRoot_op S r m x

variable {p n : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k]

theorem _root_.RamanujanBound.Variety.Map.IsRoot.eq_zero {N : Y.Mod} {φ} (r : f.IsRoot (p ^ n) N g b φ) {J : Type} {w : J → X.A} (z : ∀ j, φ (w j) = 0) {x}
    (h : x ∈ Submodule.span k (.range w)) : φ x = 0 := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => simp [a, b]
  | mem _ m => obtain ⟨j, rfl⟩ := m; exact z j
  | smul c x _ a =>
    obtain ⟨c, rfl⟩ := (bijective_iterateFrobenius k p n).2 c
    rw [Algebra.smul_def, iterateFrobenius_def, map_pow, r.mul, a, smul_zero]

theorem _root_.RamanujanBound.Theta.span_finBasis {V : Type} [AddCommGroup V] [Module k V] (W : Submodule k V) [Module.Finite k W] :
    Submodule.span k (.range fun i => (finBasis k W i : V)) = W := by
  rw [show (fun i => (finBasis k W i : V)) = W.subtype ∘ finBasis k W from rfl, Set.range_comp, Submodule.span_image]; simp

theorem isoError_root [X.Projective] [SemiLength D] {t : X.Form} (F : X.RootFrames κ ι I (p ^ n) 0) (F' : X.RootFrames κ ι I (p ^ n) t.deg)
    (ha : F'.a = F.a) (W : Submodule k X.A) (hW : W ≤ X.deg (p ^ n • F.a))
    (span : ∀ x ∈ X.deg (p ^ n • F.a), ∃ y ∈ X.deg (p ^ n • F.a - t.deg), t.val * y - x ∈ W)
    (inj : ∀ y ∈ X.deg (p ^ n • (F.a + F.a + F.a) - t.deg), t.val * y = 0 → y = 0) (u : (F.sheaf f M).obj b ⟶ (F'.sheaf f M).obj b)
    (hu : ∀ w x, F'.toRoot S ((F'.sheaf f M).of (FreydMitchellEmbedding D) b ((FreydMitchellEmbedding D).map u w)) x = F.toRoot S ((F.sheaf f M).of (FreydMitchellEmbedding D) b w) (t.val * x)) :
    isoError u ≤ finrank k W * (len (M.obj (b + f.deg F.a)) + finrank k (X.deg (F.a + F.a)) * len (M.obj (b + f.deg (F.a + F.a + F.a)))) := by
  have := Submodule.finiteDimensional_of_le hW
  choose v hv d using fun i => span (F.vec i) (by simpa using (F.frame i.1).v_mem i.2)
  rw [mul_add]; refine add_le_add ?_ ?_
  · choose π hπ using fun i => F.exists_eval S b (l := F.a) (x := finBasis k W i) (by simpa using hW (Subtype.mem _))
    refine (len_kernel_le_sum u π fun w z e => ?_).trans (by simp)
    refine ((F.sheaf f M).of_eq_zero (FreydMitchellEmbedding D)).1 ((F.system f).val_ext fun i => ?_)
    have := (F.isRoot_toRoot S (of_mem _ _ w)).eq_zero (fun j => by rw [← hπ, e j, map_zero]) ((span_finBasis W).ge (d i))
    rwa [map_sub, ← hu, z, map_zero, map_zero, AddMonoidHom.zero_apply, zero_sub, neg_eq_zero, toRoot_vec, ← map_zero ((F.system f).val M i)] at this
  let B : Submodule k X.A := .span k (.range fun i : _ × _ => (finBasis k (X.deg (F.a + F.a)) i.1 : X.A) ^ p ^ n * finBasis k W i.2)
  have mem {y w} (hy : y ∈ X.deg (F.a + F.a)) (hw : w ∈ W) : y ^ p ^ n * w ∈ B := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 ((span_finBasis _).ge hy)
    obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 ((span_finBasis _).ge hw)
    rw [← frob_apply X.A p, map_sum, Finset.sum_mul_sum]
    refine sum_mem fun i _ => sum_mem fun j _ => ?_
    rw [frob_apply, smul_pow, smul_mul_smul_comm]; exact B.smul_mem _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  let V := X.deg (p ^ n • (F.a + F.a + F.a) - t.deg) ⊓ B.comap (.mulLeft k t.val)
  have : Module.Finite k B := .span_of_finite k (Set.finite_range _)
  have le : finrank k V ≤ finrank k W * finrank k (X.deg (F.a + F.a)) :=
    (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.mulLeft k t.val).restrict (p := V) (q := B) fun _ h => h.2)
      ((injective_iff_map_eq_zero _).2 fun y e => Subtype.ext (inj y y.2.1 (congrArg Subtype.val e)))).trans
        ((finrank_range_le_card _).trans (by simp [mul_comm]))
  choose π hπ using fun i => F'.exists_eval S b (finBasis k V i).2.1
  refine (len_cokernel_le_sum u π fun w' e => ?_).trans (by simp only [Fin.sum_const, nsmul_eq_mul, ← mul_assoc]; gcongr; exacts [len_nonneg _, mod_cast le])
  have r := F'.isRoot_toRoot S (of_mem _ _ w')
  have key (i) {y z} (hy : y ∈ X.deg (p ^ n • F.a - 0)) (hz : z ∈ X.deg (p ^ n • F.a - t.deg)) (h : t.val * z - y ∈ W) :
      ∑ α, f.ring ((F.frame i).θ α y) • F'.toRoot S ((F'.sheaf f M).of (FreydMitchellEmbedding D) b w') (v (i, α)) =
        f.ring (F.s i) • F'.toRoot S ((F'.sheaf f M).of (FreydMitchellEmbedding D) b w') z := by
    simp only [← r.mul, ← map_sum]; rw [← sub_eq_zero, ← map_sub]
    refine r.eq_zero (fun j => by rw [← hπ, e j, map_zero]) ((span_finBasis V).ge ⟨sub_mem (sum_mem fun α _ =>
      X.mul_mem (X.pow_mem ((F.frame i).θ_mem α hy) _) (hv _) (by module)) (X.mul_mem (X.pow_mem (F.frame i).s_mem _) hz (by module)), ?_⟩)
    have := sub_mem (B.sum_mem (t := .univ) fun α _ => mem ((F.frame i).θ_mem α hy) (d (i, α))) (mem (F.frame i).s_mem h)
    simpa [mul_sub, (F.frame i).sum_θ hy, Finset.mul_sum, mul_left_comm t.val] using this
  obtain ⟨φ, R, E⟩ := F.exists_root (F.glues S) (m := fun j => F'.toRoot S ((F'.sheaf f M).of (FreydMitchellEmbedding D) b w') (v j))
    (fun i j => key i (RootFrame.v_mem ..) (hv j) (d j)) fun j => r.mem (hv j)
  obtain ⟨w, rfl⟩ := F.exists_of_isRoot S R
  refine ⟨w, (F'.sheaf f M).of_injective (FreydMitchellEmbedding D) b ((F'.system f).val_ext fun j => (F.glues S).ext fun i => ?_)⟩
  have m : F'.vec j ∈ X.deg (p ^ n • F.a - t.deg) := ha ▸ (F'.frame j.1).v_mem j.2
  rw [← F'.toRoot_vec S, ← F'.toRoot_vec S, hu, ← R.expand (F.frame i), ← key i (X.mul_mem t.mem m) m (by simp)]
  exact Finset.sum_congr rfl fun α _ => congrArg _ (E (i, α))

end RamanujanBound.Variety.RootFrames
