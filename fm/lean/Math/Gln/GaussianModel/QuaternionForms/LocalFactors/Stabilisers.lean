import Gln.GaussianModel.QuaternionForms.LocalFactors.MetrisableSubextensions
import Gln.GaussianModel.QuaternionForms.Cone.LocalGroups

noncomputable section
namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function Filter Topology
open GaussianFoundations (Flow)
variable {K L G : Type} [CField K] [CField L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {α : Translations K Flow.line}
  {Z : Flow} {β : Translations L (Flow.line × G)} {i : K →ₒ L} {o : α.Place} {C : o.Completion} {T : Largest C}
set_option linter.unusedSectionVars false

variable (β i T) in
structure Embedding where
  e : L →ₒ T.M.L
  base (a) : e (i a) = T.M.φ (C.ι a)
  ι : T.M.G →* Flow.line × G
  fst (σ) : (ι σ).1 = T.M.π σ
  equivariant (σ a) : T.M.T σ (e a) = e (β (ι σ) a)

variable [α.Integral]

variable (T) in
def Largest.localisation (X : α.Extension Z) : Localisation X T.M := (T.holds (eventually_localisation C X)).some

open Cone MeasureTheory in
theorem crossing_eq {X : α.Extension Z} {κ} (A : Arithmetic X.β κ) {o : Spot → α.Place} (h : ∀ v, (o v).IsOver v) {C : ∀ v, (o v).Completion}
    (T : ∀ v, Largest (C v)) : κ = .sum fun v : Spot =>
      conjMean (ENNReal.ofReal v.vol • (((T v).disc.crossing.map ((T v).localisation X).r).restrict {1}ᶜ).map Subtype.val) := by
  simp only [← Localisation.crossing]
  exact (A.splits (fun v => ((T v).localisation X).above.isOver.2 (h v)) fun v => ((T v).localisation X).B).sum

variable (T) in
theorem Extends.nonempty_embedding (x : β.Extends α i (.fst _ G)) : Nonempty (Embedding β i T) := by
  have := x.compactSpace
  obtain ⟨τ, t⟩ := T.M.covers.galois.isGalois.exists_lift (AlgClosure.emb C.F)
  obtain ⟨f, k⟩ := x.galois.isGalois.exists_lift ((τ.comp T.M.φ.toOpHom).comp C.ι)
  replace k (a) : f (i a) = τ (T.M.φ (C.ι a)) := congr($k a)
  obtain ⟨e, h⟩ := OpHom.exists_factor f τ fun a => by
    obtain ⟨Z, q, l, sub⟩ := x.exists_level (countable_singleton a)
    obtain ⟨a, rfl⟩ := sub rfl
    obtain ⟨g, -, e⟩ := l.X.out.conjugate (τ.comp (T.localisation l.X).e) (f.comp l.j) (by simp [l.base, Localisation.base, k])
    exact ⟨_, (e a).symm⟩
  have base (a) : e (i a) = T.M.φ (C.ι a) := τ.injective (by rw [h, k])
  have lift (σ) : ∃ g : Flow.line × G, g.1 = T.M.π σ ∧ ∀ a, T.M.T σ (e a) = e (β g a) := by
    obtain ⟨g, z, f⟩ := x.conjugate (e.comp (β (T.M.π σ, 1))) ((T.M.T σ).comp e) (by simp [x.apply_map, base, T.M.covers.apply_map, C.equivariant])
    exact ⟨g * ((T.M.π σ).1, 1), by simpa using z, by simpa [β.mul_apply] using f⟩
  choose ι fst eq using lift
  exact ⟨e, base, .mk' ι fun σ τ => β.eq_of_apply fun a => e.injective (by simp only [β.mul_apply, ← eq, T.M.T.mul_apply]), fst, eq⟩

namespace Embedding
variable (f : Embedding β i T) (x : β.Extends α i (.fst _ G))

theorem level {q : _ →ₜ* Z} (l : Level α β i q) (m : Localisation l.X T.M) : ∃ g, (∀ a, f.e (l.j a) = m.e (l.X.β g a)) ∧ ∀ σ, q (f.ι σ) = g * m.r σ * g⁻¹ := by
  obtain ⟨g, -, e⟩ := l.X.out.conjugate m.e (f.e.comp l.j) (by simp [l.base, m.base, f.base])
  replace e (a) : f.e (l.j a) = _ := e a
  exact ⟨g, e, fun σ => eq_mul_inv_of_mul_eq (l.X.β.eq_of_apply fun a => m.e.injective (by
    rw [mul_apply, mul_apply, ← e, ← l.equivariant, ← f.equivariant, e, m.equivariant]))⟩

include x

theorem continuous : Continuous f.ι := by
  have c : Continuous fun σ => (f.ι σ).1 := by simp only [f.fst]; fun_prop
  refine c.prodMk (((continuous_pi fun a => (β.continuous a).comp (.prodMk_right 1)).isClosedEmbedding
    fun g h e => congrArg Prod.snd (β.eq_of_apply (σ := (1, g)) (τ := (1, h)) (congrFun e))).continuous_iff.2 (continuous_pi fun a => ?_))
  obtain ⟨Z, q, l, sub⟩ := x.exists_level (countable_singleton a)
  obtain ⟨a, rfl⟩ := sub rfl
  obtain ⟨g, -, e⟩ := f.level l (T.localisation l.X)
  have : Continuous fun σ => (q ((f.ι σ).1, 1))⁻¹ * q (f.ι σ) := by simp only [e]; fun_prop
  refine (l.j.continuous.comp ((l.X.β.continuous a).comp this)).congr fun σ => ?_
  simp only [comp_apply, ← map_inv, ← map_mul, ← l.equivariant]
  congr 2; ext <;> simp

def place := red.special.comp f.e fun _ m =>
  let ⟨a, m, e⟩ := x.mem_consts.1 m; e ▸ f.base a ▸ CSubring.const_mem _ (T.M.covers.map_const (C.mem_consts.2 ⟨a, m, rfl⟩))

theorem mem_place {a} : a ∈ (f.place x).finite ↔ 0 ≤ v (f.e a) := by simp [place, Special.Place.mem_red]

theorem restrict_place : (x.restrict (f.place x)).finite = o.z.finite := CSubring.ext (by simp [mem_place, f.base, C.finite])

theorem periods_place : β.periods (f.place x) = f.ι.range := by
  have key {Z : Flow} {q : _ →ₜ* Z} (l : Level α β i q) (σ) : (∀ a, f.place x (β σ (l.j a)) = f.place x (l.j a)) ↔ ∃ τ, q (f.ι τ) = q σ := by
    have m := T.localisation l.X
    obtain ⟨g, e, k⟩ := f.level l m
    rw [← l.mem_periods x, periods_congr (y := l.X.β.shift g m.o.z) (CSubring.ext (by simp [mem_place, e, m.finite])), mem_periods_shift]
    exact ⟨fun h => (m.surjective ⟨_, h⟩).imp fun τ e => by simp [k, e, mul_assoc], fun ⟨τ, e⟩ => by simpa [← e, k, mul_assoc] using show ↑(m.r τ) ∈ l.X.β.periods m.o.z from (m.r τ).2⟩
  refine le_antisymm (fun σ h => ?_) fun σ ⟨τ, e⟩ a => ?_
  · obtain ⟨τ, -, e⟩ := (Scaled.isCompact_pos (D := T.M.G) (pos σ.1) (pos σ.1)).inter_iInter_nonempty (fun a => {τ | β (f.ι τ) a = β σ a})
      (fun a => isClosed_eq ((β.continuous a).comp (f.continuous x)) continuous_const) fun S => by
        obtain ⟨Z, q, l, sub⟩ := x.exists_level S.countable_toSet
        obtain ⟨τ, e⟩ := (key l σ).1 fun _ => h _
        have eq (a) : β (f.ι τ) (l.j a) = β σ (l.j a) := by rw [l.equivariant, l.equivariant, e]
        have : T.M.π τ = σ.1 := α.eq_of_apply fun a => i.injective (by simpa [l.base, x.apply_map, f.fst] using eq (l.X.i a))
        exact ⟨τ, by simp [← this, Cocompact.pos_coe], mem_iInter₂.2 fun a m => let ⟨a, e⟩ := sub m; e ▸ eq a⟩
    exact ⟨τ, β.eq_of_apply (mem_iInter.1 e)⟩
  obtain ⟨Z, q, l, sub⟩ := x.exists_level (countable_singleton a)
  obtain ⟨a, rfl⟩ := sub rfl
  exact (key l σ).2 ⟨τ, congrArg q e⟩ a

theorem periods_shift (g) : β.periods (β.shift g (f.place x)) = range (g * f.ι · * g⁻¹) := by
  ext σ; rw [SetLike.mem_coe, mem_periods_shift, periods_place]
  exact exists_congr fun τ => by rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]

omit x in
theorem eq_one [AlgClosed L] {σ} (h : f.ι σ = 1) {X : α.Extension Z} (m : Localisation X T.M) : m.r σ = 1 := by
  have := X.out.compactSpace
  obtain ⟨j, rfl⟩ := X.out.galois.isGalois.exists_lift i
  obtain ⟨g, -, e⟩ := X.out.conjugate (f.e.comp j) m.e fun a => (m.base a).trans (f.base a).symm
  exact Subtype.ext (X.β.faithful _ fun a => m.e.injective (by rw [← m.equivariant, e]; simp [f.equivariant, h]))

end Embedding
end QuaternionForms.Translations
