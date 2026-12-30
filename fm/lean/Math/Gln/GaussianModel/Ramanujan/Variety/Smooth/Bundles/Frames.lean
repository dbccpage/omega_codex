import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle
import Gln.GaussianModel.Ramanujan.Variety.Points.Ample

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Filter TensorProduct
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {S : Set X.Point} {x : X.Point} {M : X.Mod}

namespace Map
variable (f : Map Y X) (c : M →ₗ[X.A] X.A)

def pullCovector : f.Pull M →ₗ[Y.A] Y.A := f.descLin (f.ring.toSemilinearMap.comp c)

@[simp] theorem pullCovector_toPull (m : M) : f.pullCovector c (f.toPull M m) = f.ring (c m) := f.descLin_toPull _ m

theorem pullCovector_mem {g : X.G} (h : c ∈ M.homDeg X.O g) : f.pullCovector c ∈ (f.pull M).homDeg Y.O (f.deg g) := fun _ _ hm =>
  f.pull_induction hm (fun _ e _ hb m hm p => by simpa [← p, add_assoc] using Y.mul_mem hb (f.map_mem (h e m hm)) rfl)
    fun _ _ p q => by simpa using add_mem p q

end Map

namespace Mod.Frame
variable {s : X.Form} {ι : Type} [Fintype ι] (F : M.Frame s ι)

def toFree : M ⟶ X.free fun i => s.deg - F.deg i :=
  ⟨(Finsupp.linearEquivFunOnFinite X.A X.A ι).symm.toLinearMap ∘ₗ .pi F.coord, fun h => (Submodule.mem_iInf _).2 fun i => F.coord_mem i _ _ h⟩

def ofFree : (X.free fun i => s.deg - F.deg i) ⟶ M.twist s.deg :=
  ⟨Finsupp.linearCombination X.A F.vec, fun h => Submodule.sum_mem _ fun i _ => M.smul_mem' ((Submodule.mem_iInf _).1 h i) (F.vec_mem i) (by simp [add_assoc])⟩

@[simp] theorem toFree_apply (m : M) (i : ι) : F.toFree m i = F.coord i m := rfl
theorem ofFree_apply (c : ι →₀ X.A) : F.ofFree c = ∑ i, c i • F.vec i := Finsupp.sum_fintype _ _ (by simp)
@[simp] theorem ofFree_toFree_apply (m : M) : F.ofFree (F.toFree m) = s.val • m := (F.ofFree_apply _).trans (F.sum_coord m)
theorem toFree_ofFree : F.toFree ≫ F.ofFree = M.mul s := hom_ext F.ofFree_toFree_apply

theorem coord_sum (c : ι → X.A) (i : ι) : F.coord i (∑ j, c j • F.vec j) = s.val * c i := by
  rw [map_sum, Fintype.sum_eq_single i fun j n => by simp [F.coord_ne n.symm]]
  simp [F.coord_self, mul_comm]

@[simp] theorem toFree_ofFree_apply (c : ι →₀ X.A) : F.toFree (F.ofFree c) = s.val • c := by
  rw [ofFree_apply]; exact Finsupp.ext (F.coord_sum c)

@[simps] def mul (t : X.Form) : M.Frame (s * t) ι :=
  ⟨F.deg, F.vec, fun i => t.val • F.coord i, F.vec_mem, fun i g m h => X.mul_mem t.mem (F.coord_mem i g m h) (by rw [Form.deg_mul]; abel),
    fun m => by simp [mul_comm s.val, mul_smul, ← Finset.smul_sum, F.sum_coord], by simp [F.coord_self, mul_comm], fun n => by simp [F.coord_ne n]⟩

@[simps] def twist (g : X.G) : (M.twist g).Frame s ι :=
  ⟨fun i => F.deg i - g, F.vec, F.coord, fun i => M.mem_of_eq (F.vec_mem i) (by abel), fun i _ m h => X.O.mem_of_eq (F.coord_mem i _ m h) (by abel),
    F.sum_coord, F.coord_self, F.coord_ne⟩

@[simps] def pull (f : Map Y X) : (f.pull M).Frame (f.form s) ι where
  deg i := f.deg (F.deg i)
  vec i := f.toPull M (F.vec i)
  coord i := f.pullCovector (F.coord i)
  vec_mem i := f.toPull_mem (F.vec_mem i)
  coord_mem i := by simpa using f.pullCovector_mem _ (F.coord_mem i)
  sum_coord m := by
    have : ∑ i, (f.pullCovector (F.coord i)).smulRight (f.toPull M (F.vec i)) = f.ring s.val • LinearMap.id :=
      Map.Pull.ext f fun m => by simpa using congr(f.toPull M $(F.sum_coord m))
    simpa using congr($this m)
  coord_self := by simp [F.coord_self]
  coord_ne n := by simp [F.coord_ne n]

theorem isoOn : X.IsoOn s.chart F.toFree.hom := fun x hx =>
  ⟨x.injective_iff.2 fun m z => ⟨_, hx, by rw [← F.ofFree_toFree_apply, z, map_zero]⟩, x.surjective_iff.2 fun c => ⟨_, hx, _, F.toFree_ofFree_apply c⟩⟩

include F
theorem flatOn : X.FlatOn s.chart M := F.isoOn.flatOn_iff.2 flatOn_of_flat
theorem freeRank (hx : s.val ∉ x.ideal) : x.freeRank M = Fintype.card ι := (F.isoOn.freeRank_eq hx).trans (x.freeRank_basis Finsupp.basisSingleOne)

end Mod.Frame

variable [IsNoetherianRing X.A] [Module.Finite X.A M]

private theorem cover {P : X.Form → Prop} (h : ∀ x ∈ S, ∃ s : X.Form, s.val ∉ x.ideal ∧ P s) :
    ∃ (n : ℕ) (s : Fin n → X.Form), (∀ i, P (s i)) ∧ ∀ x ∈ S, ∃ i, (s i).val ∉ x.ideal := by
  obtain ⟨t, ht⟩ := (TopologicalSpace.NoetherianSpace.isCompact S).elim_finite_subcover (fun s : Subtype P => s.1.chart) (fun s => s.1.isOpen_chart)
    fun x hx => (h x hx).elim fun s e => Set.mem_iUnion.2 ⟨⟨s, e.2⟩, e.1⟩
  refine ⟨_, fun i => (t.equivFin.symm i).1.1, fun i => (t.equivFin.symm i).1.2, fun x hx => ?_⟩
  obtain ⟨s, m, n⟩ := Set.mem_iUnion₂.1 (ht hx)
  exact ⟨t.equivFin ⟨s, m⟩, by simpa using n⟩

theorem FlatOn.eventually_frame (h : X.FlatOn S M) {a : X.G} (ha : X.Ample a) (g : X.G) : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S,
    ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ F : M.Frame s (Fin (x.freeRank M)), ∀ i, F.deg i = g + n • a := by
  obtain ⟨r, d, v, hv, e⟩ := M.exists_generators (S := ⊤) Module.Finite.fg_top
  filter_upwards [eventually_all.2 fun i => ha.eventually_generated (g - d i)] with n gen x hx
  choose b hb nb using fun i => gen i x
  obtain ⟨w, i⟩ := h.exists_isoOn_of_span hx (v := (Subtype.val : M.deg (g + n • a) → M)) fun m =>
    ⟨∏ i, b i, x.ideal.primeCompl.prod_mem fun i _ => nb i, by
      refine (Submodule.span_le (p := .comap (LinearMap.lsmul X.A M (∏ i, b i)) (.span X.A (.range (Subtype.val : M.deg _ → M))))).2
        (Set.range_subset_iff.2 fun i => ?_) (e.ge (Submodule.mem_top (x := m)))
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.lsmul_apply, hc, mul_comm _ c, mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, M.smul_mem' (hb i) (hv i) (by abel)⟩, rfl⟩)⟩
  obtain ⟨s, ns, F, e, -⟩ := i.exists_frame (d := fun _ => g + n • a) fun i => (w i).2
  exact ⟨s, ns, F, congrFun e⟩

theorem FlatOn.exists_frames (h : X.FlatOn S M) : ∃ (n : ℕ) (s : Fin n → X.Form) (r : Fin n → ℕ),
    (∀ i, Nonempty (M.Frame (s i) (Fin (r i)))) ∧ ∀ x ∈ S, ∃ i, (s i).val ∉ x.ideal := by
  obtain ⟨n, s, p, c⟩ := cover (S := S) (P := fun s => ∃ r, Nonempty (M.Frame s (Fin r))) fun _ hx => (h.exists_frame hx).imp fun _ e => ⟨e.1, _, e.2⟩
  choose r p using p
  exact ⟨n, s, r, p, c⟩

theorem FlatOn.eventually_frames (h : X.FlatOn S M) {r : ℕ} (hr : ∀ x ∈ S, x.freeRank M = r) {a : X.G} (ha : X.Ample a) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ g', ∀ᶠ m : ℕ in atTop, ∃ (c : ℕ) (s : Fin c → X.Form) (F : ∀ j, M.Frame (s j) (Fin r)),
      (∀ j, (s j).deg = g' + m • a) ∧ (∀ j i, (F j).deg i = g + n • a) ∧ ∀ x ∈ S, ∃ j, (s j).val ∉ x.ideal := by
  filter_upwards [h.eventually_frame ha g] with n p g'
  obtain ⟨_, s, p, c⟩ := cover (S := S) (P := fun s => ∃ F : M.Frame s (Fin r), ∀ i, F.deg i = g + n • a) fun x hx => hr x hx ▸ p x hx
  filter_upwards [eventually_all.2 fun i => ha.eventually_generated (g' - (s i).deg)] with m gen
  obtain ⟨_, t, q, c⟩ := cover (S := S) (P := fun s => s.deg = g' + m • a ∧ ∃ F : M.Frame s (Fin r), ∀ i, F.deg i = g + n • a) fun x hx => by
    obtain ⟨i, ns⟩ := c x hx
    obtain ⟨b, hb, nb⟩ := gen i x
    obtain ⟨F, e⟩ := p i
    exact ⟨s i * ⟨_, b, hb⟩, x.isPrime.mul_notMem ns nb, by simp only [Form.deg_mul]; abel, F.mul _, e⟩
  choose d F e using q
  exact ⟨_, t, F, d, e, c⟩

end RamanujanBound.Variety
