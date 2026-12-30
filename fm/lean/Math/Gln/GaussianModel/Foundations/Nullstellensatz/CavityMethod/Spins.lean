import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Basic

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Cavity
open Galois Label MeasureTheory Set Topology Equiv

variable {L Ω : Lin} [Tensor L] [Tensor Ω] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {P : Spins} {y : ℕ → Label L G}

structure IsSpin (P : Spins) (y : ℕ → Label L G) (j : SitedFieldEmbedding L Ω) (x : Label Ω G) : Prop where
  «on» : x.In (On (P.sites {0}))
  eq (v w) : (y v * (y w)⁻¹).image j.toEmb = x.image (P.copy v) * (x.image (P.copy w))⁻¹

structure Dials (P : Spins) (y : ℕ → Label L G) : Prop where
  commute (v w) : (y v).Commute (y w)
  «on» (v) : (y v).In (On (P.sites {0, v}))
  apart : ∃ D, (y 0).In (On D) ∧ ∀ v ≠ 0, (y v).In (On Dᶜ)
  spin : ∃ (E : Extension L) (x : _), IsSpin P y E.j x

variable [CompactSpace G] [Complete L] [Complete Ω]

theorem exists_joint (c : ∀ v w, (y v).Commute (y w)) (B : Finset ℕ) :
    ∃ w : Label L (ℕ → G), (∀ v ∈ B, w.map (· v) = y v) ∧ ∀ C : Class L, C.Closed → (∀ v ∈ B, (y v).In C) → w.In C := by
  induction B using Finset.induction with
  | empty => exact ⟨(y 0).map fun _ => 1, by simp, fun C _ _ => in_of_measurable _ fun V m => by by_cases h : 1 ∈ V <;> simp [m, h, C.top, C.bot]⟩
  | insert v B _ ih =>
    obtain ⟨w, e, m⟩ := ih
    obtain ⟨w', rfl, e'⟩ := (Label.Commute.symm (m _ (y v).closed_inv fun w _ => c v w)).exists_joint
    refine ⟨w'.map fun p => Function.update p.1 v p.2, fun u h => ?_, fun C c h =>
      (in_of_coordinates c (m C c fun u k => h u (by simp [k])) (e' ▸ h v (by simp))).map⟩
    obtain rfl | n := eq_or_ne u v
    · simpa using e'
    · simpa [n] using e u (by simpa [n] using h)

theorem commute_copies {a b : Label Ω G} (o : a.In (On (P.sites {0}))) (o' : b.In (On (P.sites {0}))) (c : a.Commute b) (v w) :
    (a.image (P.copy v)).Commute (b.image (P.copy w)) := by
  obtain rfl | n := eq_or_ne v w; · simpa
  exact In.commute (fun V => P.on_copy (o V) v) (fun V => P.on_copy (o' V) w) (P.disjoint_sites (by simpa))

theorem exists_dials [T2Space G] (p : (⊤ : SubField L).HasPackings) {c : Label L G} {S g} (h : c.IsCocycle S g) (μ : Measure G) [IsProbabilityMeasure μ] :
    ∃ (P : Spins) (y : ℕ → Label L G), Dials P y ∧ (y 0).law = μ ∧ ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding L Ω) {u : Label Ω G},
      u.Solves (c.image j.toEmb) S g → ((y 0).image j.toEmb).Commute u ∧ IsSpin P y j ((y 0).image j.toEmb * u) := by
  let _ := TopologicalSpace.metrizableSpaceMetric G
  obtain ⟨a, D, law, -, n, d, o⟩ := p.exists_label μ h.countable
  obtain ⟨P, e, -⟩ := exists_spins (h.countable.union n) countable_empty
  have lS : S ⊆ P.sites {0} := e ▸ subset_union_left
  have lD : D ⊆ P.sites {0} := e ▸ subset_union_right
  have ex v : ∃ y : Label L G, (v = 0 → y = a) ∧ ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding L Ω) {u : Label Ω G},
      u.Solves (c.image j.toEmb) S g → y.image j.toEmb = (a.image j.toEmb * u).image (P.copy v) * u⁻¹ := by
    obtain rfl | n := eq_or_ne v 0
    · exact ⟨a, fun _ => rfl, fun j u s => by
        rw [show (a.image j.toEmb * u).image (P.copy 0) = a.image j.toEmb * u from Label.ext fun _ _ => P.copy_zero _, ((o.emb j).commute s.1 d.symm).mul_inv_cancel_right]⟩
    obtain ⟨k, k₁, k₂⟩ := Site.exists_glue₂ h.countable (h.countable.image g) (P.move (swap 0 v)) g⁻¹ h.disjoint
      ((P.disjoint_sites (disjoint_singleton.2 n)).mono ((image_mono lS).trans (by simp)) (by simpa))
    refine ⟨a.image (P.copy v) * c.image (perm k), n.elim, fun j u s => ?_⟩
    have c₁ := commute_copies ((o.emb j).subset lD) (s.1.subset lS) ((o.emb j).commute s.1 d.symm) v
    have c₂ := commute_copies (s.1.subset lS) (s.1.subset lS) (.refl u) v 0
    have z : u.image (P.copy 0) = u := by ext1; simp
    simp only [Label.image_mul, Label.image_perm, ← ((solves_iff h.disjoint).1 s).2, Label.image_inv, perm_perm]
    rw [s.1.congr k₁, s.1.fixed (g := k * g) fun s m => by simpa using k₂ _ ⟨s, m, rfl⟩, (c₁ v).mul_assoc (z ▸ c₁ 0).inv_right (z ▸ c₂).inv_right]
  choose y y0 eq using ex
  obtain rfl := y0 0 rfl
  have all {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding L Ω) {u : Label Ω G} (s : u.Solves (c.image j.toEmb) S g) :
      IsSpin P y j ((y 0).image j.toEmb * u) ∧ ∀ v w, (y v).Commute (y w) := by
    have x := ((o.emb j).subset lD).mul (s.1.subset lS) (On.closed _)
    have c₁ := commute_copies x x (.refl _)
    have c₂ v := commute_copies x (s.1.subset lS) (((o.emb j).commute s.1 d.symm).mul_left (.refl u)) v 0
    rw [show u.image (P.copy 0) = u by ext1; simp] at c₂
    refine ⟨⟨x, fun v w => ?_⟩, fun v w => (commute_image j.toEmb).1 ?_⟩ <;>
      obtain ⟨W, e₁, e₂, e₃, -⟩ := exists_joint₄ (c₁ v w) (c₂ v) (c₂ v) (c₂ w) (c₂ w) (.refl u)
    · rw [Label.image_mul, Label.image_inv, eq v j s, eq w j s, ← e₁, ← e₂, ← e₃]; simp [mul_assoc]
    · rw [eq v j s, eq w j s, ← e₁, ← e₂, ← e₃]; simp
  refine ⟨P, y, ?_, law, fun j _ s => ⟨(o.emb j).commute s.1 d.symm, (all j s).1⟩⟩
  obtain ⟨Ω, _, _, j, u, s⟩ := h.exists_solution p
  have on v {T} (l : P.sites {v} ⊆ T) (l' : S ⊆ T) : (y v).In (On T) := fun V => j.on_iff.1 <| by
    rw [← Label.image_apply, eq v j s]
    exact In.mul (fun V => On.mono (P.on_copy ((all j s).1.on V) v) l) (s.1.subset l').inv (On.closed _) V
  exact ⟨(all j s).2, fun v => on v (P.sites_mono (by simp)) (lS.trans (P.sites_mono (by simp))), ⟨D, o, fun v n =>
    on v ((P.disjoint_sites (disjoint_singleton.2 n)).mono_right lD).subset_compl_right d.subset_compl_right⟩, ⟨Ω, j⟩, _, (all j s).1⟩

namespace Dials
variable (h : Dials P y)
include h

theorem copy (π : Perm ℕ) (v w) : (y v * (y w)⁻¹).image (perm (P.move π)) = y (π v) * (y (π w))⁻¹ := by
  obtain ⟨E, x, s⟩ := h.spin
  have e v : (x.image (P.copy v)).image (perm (P.move π)) = x.image (P.copy (π v)) := Label.ext fun V _ => P.move_copy (s.on V) π v
  rw [← image_inj E.j.toEmb, Label.image_perm, s.eq, s.eq, Label.image_mul, Label.image_inv, e, e]

theorem on_pair (v w) : (y v * (y w)⁻¹).In (On (P.sites {v, w})) := fun V => by
  obtain ⟨E, x, s⟩ := h.spin
  rw [← E.j.on_iff, ← Label.image_apply, s.eq]
  exact In.mul (fun V => P.on_mono (P.on_copy (s.on V) v)) (In.inv fun V => P.on_mono (P.on_copy (s.on V) w)) (On.closed _) V

theorem parallel {V : Set G} (n : V ∈ 𝓝 1) (m : MeasurableSet V) (k : ℕ) :
    ((Finset.range k).offDiag.inf fun p => (y p.1 * (y p.2)⁻¹) V) ≠ ⊥ := by
  obtain ⟨E, x, s⟩ := h.spin
  obtain ⟨g, pos⟩ := x.law.nonempty_support (NeZero.ne _)
  obtain ⟨U, o, u, l⟩ := exists_nhds_square (x := g) (ContinuousAt.preimage_mem_nhds (f := fun p : G × G => p.1 * p.2⁻¹) (t := V) (by fun_prop) (by simpa))
  have le : P.power (x U) k ≤ E.j ((Finset.range k).offDiag.inf fun p => (y p.1 * (y p.2)⁻¹) V) := by
    simp only [Hom.map_finsetInf, Finset.le_inf_iff, Finset.mem_offDiag, Finset.mem_range]
    refine fun p q => (le_inf (P.power_le _ q.1) (P.power_le _ q.2.1)).trans ?_
    obtain ⟨w, e, e'⟩ := (commute_copies s.on s.on (.refl x) p.1 p.2).exists_joint
    rw [← Label.image_apply, ← Label.image_apply, ← Label.image_apply, s.eq, ← e, ← e']
    simp only [inv_map, map_mul_map, Label.map_apply, m, o.measurableSet]
    rw [← w.inter (measurable_fst o.measurableSet) (measurable_snd o.measurableSet)]
    exact w.mono (m.preimage (by fun_prop)) l
  intro e
  have := P.rk_power (s.on U) k
  rw [e, Lax.map_bot, le_bot_iff] at le
  rw [le, rk_bot] at this
  exact ((Measure.mem_support_iff_forall g).1 pos U (o.mem_nhds u)).ne' ((x.eq_bot_iff o.measurableSet).1 (rk_eq_zero.1 (eq_zero_of_pow_eq_zero this.symm)))

end Dials
end GaussianFoundations.Nullstellensatz.Cavity
