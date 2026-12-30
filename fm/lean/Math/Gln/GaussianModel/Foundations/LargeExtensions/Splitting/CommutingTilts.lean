import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.NearbyTilts
import Gln.GaussianModel.Foundations.LargeExtensions.Roots.DirectImage
import Gln.GaussianModel.Foundations.Galois.Label.JointLabel

noncomputable section
namespace GaussianFoundations.Splitting
open Lin.Sub Galois Roots MeasureTheory Topology
open Filter hiding map comap
variable {L Ω : Lin} [World L] [Tensor Ω] [Complete Ω] {ι G : Type} [Finite ι] [MeasurableSpace G] {u : Label Ω G} {j : SitedFieldEmbedding L Ω}
  {T : Set Site} {V : Set G} {ε r : ℝ}

section
variable {A : G → Ω.Sub ι} {X B : Ω.Sub ι} (h : u.HasIntegral A X) (o : u.In (On T))
include h o

theorem dist_event_le (b : On Tᶜ B) (v : MeasurableSet V) (d : ∀ t ∈ V, dist (A t) B ≤ ε) :
    dist (X ⊓ (u V).pow ι) (B ⊓ (u V).pow ι) ≤ ε * rk (u V) := by
  rw [h.dist_inf_event (Label.hasIntegral_on o b) v, u.rk_eq v]
  exact (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (E := ℝ) (by simp) (by simpa using d))

theorem share {F : Ω.Sub Unit} (a : ∀ t, On Tᶜ (A t)) (e : ∀ t, rk (A t) = r) (f : On T F) (i : u.Inv F) : rk (X ⊓ F.pow ι) = r * rk F := by
  obtain ⟨C, c, -, l, k⟩ := h.exists_seq
  refine tendsto_nhds_unique (((Continuous.tendsto (f := fun X => rk (X ⊓ F.pow ι)) (by fun_prop) _).comp l).congr fun n => ?_) tendsto_const_nhds
  have m t := Label.inv_of_indep (c n t)
  have s := u.sum_inf (B := .const G (F.pow ι)) m fun _ => u.Inv.pow i
  have p := congrArg rk (u.sum_map (C n) (· ⊓ F.pow ι) fun t => u.Inv.inf (m t) (u.Inv.pow i))
  have q := congrArg rk ((u.sum_const F).symm.trans (u.sum_map (C n) (fun _ => F) fun _ => i))
  rw [u.rk_sup_parts] at p q; rw [u.sum_const] at s
  rw [Function.comp, ← s, q, Finset.mul_sum]
  refine p.trans (Finset.sum_congr rfl ((C n).forall_mem_range.2 fun t => ?_))
  obtain ⟨s, k⟩ := k n t
  rw [inf_assoc, ← Lin.Sub.pow_inf, ← k, rk_inf_pow (Indep.symm ⟨T, (On _).inf f (o _), a s⟩), e, pow_unit]

end

def cut {c : Label L G} (n : c.In Neutral) (v : MeasurableSet V) : Cut L := ⟨c V, c Vᶜ, c.isCompl v, n _, n _⟩

theorem inv_iff_splits {c : Label L G} (n : c.In Neutral) {X : L.Sub ι} : c.Inv X ↔ ∀ V (v : MeasurableSet V), (cut n v).Splits X := Label.inv_iff

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

omit [Complete Ω] in
theorem rk_event_pos (n : ∀ g {V}, MeasurableSet V → rk (u ((· * g⁻¹) ⁻¹' V)) = rk (u V)) (v : MeasurableSet V) (m : V ∈ 𝓝 1) : 0 < rk (u V) := by
  refine lt_of_lt_of_le ((rk_nonneg _).lt_of_ne' fun e => ?_) (rk_mono (u.mono v interior_subset))
  have t := (u.isCompl (measurableSet_interior (s := V))).sup_eq_top
  rw [rk_eq_zero.1 e, bot_sup_eq] at t
  simpa using congrArg rk (eq_bot_of_translates (u := u) (R := ⊤) isOpen_interior (mem_interior_iff_mem_nhds.2 m) fun g =>
    (eq_of_le_of_rk_le le_top (by rw [n g measurableSet_interior.compl, t])).ge)

variable [SecondCountableTopology G]

theorem inv_iff_of_isMul {c v : Label Ω G} (m : Label.IsMul c v u) {X : Ω.Sub ι} (i : v.Inv X) : c.Inv X ↔ u.Inv X := by
  obtain ⟨k, rfl⟩ := Label.isMul_iff.1 m
  exact ⟨(Label.inv_mul · i), fun h => k.mul_inv_cancel_right ▸ Label.inv_mul h (v.inv_le_map i)⟩

def HasCocycle (j : SitedFieldEmbedding L Ω) (u : Label Ω G) : Prop :=
  ∀ A : Set Site, A.Countable → ∃ (c : Label L G) (v : Label Ω G), c.In Neutral ∧ v.In (On Aᶜ) ∧ Label.IsMul (c.image j.toEmb) v u

namespace HasCocycle
variable (h : HasCocycle j u) {t : Tilt (L.Sub ι)} {X Y : L.Sub ι}
include h

theorem inv (k : t.All fun Z => u.Inv (j Z)) (H : ∀ c : Cut L, t.All c.Splits → c.Splits X) : u.Inv (j X) := by
  obtain ⟨A, a, x, o⟩ := Site.exists_large ((eventually_on X).and (t.all eventually_on).eventually)
  obtain ⟨c, v, n, off, m⟩ := h A a
  have e {Z : L.Sub ι} (z : On A Z) : u.Inv (j Z) ↔ ∀ V (v : MeasurableSet V), (cut n v).Splits Z := by
    rw [← inv_iff_of_isMul m (Label.inv_of_indep fun V => ⟨A, j.on z, off V⟩), Label.inv_image, inv_iff_splits n]
  exact (e x).2 fun V v => H _ ((o.and k).imp fun Z z => (e z.1).1 z.2 V v)

theorem inv_step (k : t.All fun Z => u.Inv (j Z)) (D s) : u.Inv (j (t.step D s)) := h.inv k fun _ h => (h.splits D s).1

theorem inv_piece (p : IsSubbundlePair X Y) (x : u.Inv (j X)) (y : u.Inv (j Y)) (s) : u.Inv (j (step X Y s)) :=
  h.inv (t := .cons 0 X (.cons 0 Y .nil)) ⟨x, y, ⟨⟩⟩ fun _ h => h.1.step h.2.1 p s

end HasCocycle
end GaussianFoundations.Splitting
