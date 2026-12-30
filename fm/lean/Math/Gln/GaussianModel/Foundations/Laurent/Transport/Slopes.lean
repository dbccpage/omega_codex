import Gln.GaussianModel.Foundations.Laurent.Transport.Defs

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label Ser
variable {R F F' : Type} [OpField R] [OpField F] [OpField F'] {T U ι : Type*} [MeasurableSpace T] [MeasurableSpace U]
  {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H]
  {a b : Frame} {σ τ c : ℝ} {s : Scalar (Ser (Ser F))}
set_option linter.unusedSectionVars false

namespace Label

theorem in_of_separating [Fintype ι] [StandardBorelSpace T] {U : ι → Type*} [∀ i, MeasurableSpace (U i)] [∀ i, StandardBorelSpace (U i)] {u : Label R T}
    (V : ℝ → AddSubgroup R) (cl : ∀ a, IsClosed (V a : Set R)) (one : 1 ∈ V 0) (mul : ∀ {a b x y}, x ∈ V a → y ∈ V b → x * y ∈ V (a + b))
    {f : ∀ i, T → U i} (m : ∀ i, Measurable (f i)) (inj : ∀ x y, (∀ i, f i x = f i y) → x = y) {a : ι → ℝ} (h : ∀ i, (u.map (f i) (m i)).In (V (a i))) :
    u.In (V (∑ i, a i)) := by
  have e := (measurable_pi_iff.2 m).measurableEmbedding fun x y e => inj x y (congrFun e)
  have box {B : ∀ i, Set (U i)} (b : ∀ i, MeasurableSet (B i)) : u.map _ e.measurable (univ.pi B) ∈ V (∑ i, a i) := by
    rw [map_apply _ (.univ_pi b), show _ ⁻¹' _ = ⋂ i ∈ Finset.univ, f i ⁻¹' B i by ext; simp]
    classical induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => simpa
    | insert i s n q =>
      rw [Finset.set_biInter_insert, Finset.sum_insert n, ← u.mul (m i (b i)) (s.measurableSet_biInter fun i _ => m i (b i))]
      exact mul (by simpa [b] using h i (B i)) q
  have := (u.map _ e.measurable).in_of_generators generateFrom_pi.symm isPiSystem_pi (cl (∑ i, a i)) (by simpa using box fun _ => .univ)
    fun _ ⟨B, b, e⟩ => e ▸ box fun i => b i trivial
  exact in_of_measurable fun B b => by simpa [e.measurableSet_image.2 b, e.injective.preimage_image] using this ((fun x i => f i x) '' B)

variable {u : Label (Ser (Ser F)) T} {v : Label (Ser (Ser F)) U} {x y : Label (Ser (Ser F)) G}

theorem In.slopeLE (h : u.In (ValAt (F := F) σ c)) : u.SlopeLE σ := fun _ l => ⟨c, fun B => ValAt.mono_radius (h B) l.le⟩
theorem slopeLE_const (x : T) : (const (Ser (Ser F)) x).SlopeLE σ := fun _ _ => ⟨0, in_const (zero_mem _) ValAt.one x⟩

namespace SlopeLE

theorem mono (h : u.SlopeLE σ) (l : σ ≤ τ) : u.SlopeLE τ := fun r k => h r (l.trans_lt k)
theorem map (h : u.SlopeLE σ) {f : T → U} {m} : (u.map f m).SlopeLE σ := fun r l => (h r l).imp fun _ h => h.map
theorem copy (h : u.SlopeLE σ) (g : Sym) : (g • u).SlopeLE σ := fun r l => (h r l).imp fun _ h B => ValAt.copy (h B)

theorem pair (h : u.SlopeLE σ) (k : v.SlopeLE σ) : (u.pair v).SlopeLE σ := fun r l =>
  let ⟨_, h⟩ := h r l; let ⟨_, k⟩ := k r l; ⟨_, in_pair (isClosed_valAt ..) fun A B => ValAt.mul (h A) (k B)⟩

theorem mul (h : x.SlopeLE σ) (k : y.SlopeLE σ) : (x * y).SlopeLE σ := (h.pair k).map
theorem inv (h : x.SlopeLE σ) : x⁻¹.SlopeLE σ := h.map

end SlopeLE
end Label

namespace Link
variable {l m n : Link (Ser (Ser F)) G} {m' : Link (Ser (Ser F)) H}

theorem EntryIdempotentsMem.slopeLE (h : m.EntryIdempotentsMem (ValAt (F := F) σ c)) : m.SlopeLE σ := fun _ l => ⟨c, h.mono fun _ v => ValAt.mono_radius v l.le⟩
theorem slopeLE_of (ab : a ⫫ b) (h : (m a b).SlopeLE σ) : m.SlopeLE σ := fun r l => (h r l).imp fun _ h => in_of ab h fun _ _ => ValAt.copy
theorem Poles.in_taylor {m : Link (Ser F) G} (h : m.Poles c) : (m.image taylor).EntryIdempotentsMem (ValAt (F := F) 0 (-c)) := fun a b B => ValAt.taylor (h a b B)
theorem Poles.in_C {m : Link (Ser F) G} (h : m.Poles c) : (m.image C).EntryIdempotentsMem (ValAt (F := F) 0 (-c)) := fun a b B => ValAt.C (h a b B)

namespace SlopeLE

theorem label (h : m.SlopeLE σ) (a b) : (m a b).SlopeLE σ := fun r l => (h r l).imp fun _ h => h a b
theorem mono (h : m.SlopeLE σ) (l : σ ≤ τ) : m.SlopeLE τ := fun r k => h r (l.trans_lt k)
theorem inv (h : m.SlopeLE σ) : m⁻¹.SlopeLE σ := fun r l => (h r l).imp fun _ h => h.inv
theorem push (h : m.SlopeLE σ) (π : G →ₜ* H) : (m.push π).SlopeLE σ := fun r l => (h r l).imp fun _ h => h.push π

theorem prod (h : m.SlopeLE σ) (k : m'.SlopeLE σ) : (m.prod m').SlopeLE σ := fun r l =>
  let ⟨_, h⟩ := h r l; let ⟨_, k⟩ := k r l; ⟨_, in_prod (isClosed_valAt ..) h k fun _ p _ q => ValAt.mul p q⟩

theorem mul (h : l.SlopeLE σ) (k : m.SlopeLE σ) : (l * m).SlopeLE σ := fun r l =>
  let ⟨_, h⟩ := h r l; let ⟨_, k⟩ := k r l; ⟨_, Link.in_mul (isClosed_valAt ..) h k fun _ p _ q => ValAt.mul p q⟩

theorem subst (h : m.SlopeLE σ) (z : 0 ≤ σ) (p : 0 < ord s) (k : algebraMap _ (Ser (Ser F)) s ∈ ValAt 0 0) : (m.image (subst s)).SlopeLE (σ / ord s) := by
  have o : (0 : ℝ) < ord s := mod_cast p
  refine fun r l => (h (r * ord s) ((div_lt_iff₀ o).1 l)).imp fun _ h a b B => ValAt.subst (h a b B) p ?_
  simpa using ValAt.tail k Val.scalar ((div_nonneg z o.le).trans l.le)

theorem subst_const {s : Scalar (Ser F)} (h : m.SlopeLE σ) (z : 0 ≤ σ) (p : 0 < ord s) : (m.image (Ser.subst ((Ser.map C).scalar s))).SlopeLE (σ / ord s) := by
  simpa using h.subst (s := (Ser.map C).scalar s) z (by simpa) (valAt_zero (F := F) ▸ Val₂.map_C (Val.mono Val.scalar (mod_cast p.le)))

end SlopeLE

theorem slopeLE_subst_iff {s : Scalar (Ser F)} (z : 0 ≤ σ) (o : ord s = 1) : (m.image (subst ((Ser.map C).scalar s))).SlopeLE σ ↔ m.SlopeLE σ := by
  refine ⟨fun h => ?_, fun h => by simpa [o] using h.subst_const (s := s) z (by omega)⟩
  obtain ⟨u, p, -, e⟩ := exists_subst_inverse o
  have : (subst ((Ser.map C).scalar u)).scalar ((Ser.map C).scalar s) = t (Ser F) := by
    simpa [scalar_eq_iff, o, map_subst] using congrArg (fun φ => Ser.map C (φ (algebraMap _ _ (t F)))) e
  simpa [p, o, subst_comp_subst, this] using h.subst_const (s := u) z (by omega)

theorem slopeLE_map_iff {φ : Ser F →ₒ Ser F'} (h : Scales φ c) : (m.image (Ser.map φ)).SlopeLE σ ↔ m.SlopeLE (σ / c) := by
  have e r a : (m.image (Ser.map φ)).EntryIdempotentsMem (ValAt (F := F') r a) ↔ m.EntryIdempotentsMem (ValAt (F := F) (r / c) (a / c)) := by simp [EntryIdempotentsMem, Label.In, h.mem_valAt_iff]
  have p := h.pos
  simp only [SlopeLE, e]
  refine ⟨fun k r l => ?_, fun k r l => ?_⟩
  · obtain ⟨a, k⟩ := k (r * c) ((div_lt_iff₀ p).1 l); exact ⟨a / c, by simpa [p.ne'] using k⟩
  · obtain ⟨a, k⟩ := k (r / c) (by gcongr); exact ⟨a * c, by simpa [p.ne']⟩

end Link
end GaussianFoundations.Laurent
