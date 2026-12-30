import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.HallQuotient
import Gln.GaussianModel.AllRanks.LefschetzLift.Tensor.Main
import Gln.GaussianModel.AllRanks.LefschetzLift.AmbientSpaces

namespace FormsAsCovers.Summit.Near

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set RamanujanBound
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (ev lies_ev)
open Grand.Lift (Values Stable Induces Step home)

variable {K : Type} [OpField K]

variable (K) in
structure Copy where
  L : Type
  [field : OpField L]
  j : K →ₒ L
  T : K →+* L
  const (c) : T (ev c) = ev (j c)
  lies {S : Set Site} {x} : Lies (range odd ∪ S) x → Lies (range odd ∪ S) (T x)

namespace Copy

attribute [instance] field

theorem lies_odd (C : Copy K) {x} (o : Lies (range odd) x) : Lies (range odd) (C.T x) := by simpa using C.lies (S := ∅) (by simpa using o)

variable (K) in
structure Wish where
  (J I : Type)
  z : J → ℝ
  Maps : K → J → J → Prop
  y : I → K
  target : I → J
  s : I → ℝ
  lies (i) : Lies (range odd) (y i)

namespace Wish

variable (w : Wish K)

structure ProportionalSubspaces (W : Values) (ψ : K →+* W.End) (𝒳 : Set W.Sub) extends Grows W where
  Z : w.J → next.Sub
  stable (j f) : (∀ x, Commute (ψ x) f) → (Z j).map (op f) ≤ Z j
  maps (ψ' : K →+* W.End) {y j k} : (∀ x, Lies (range odd) x → ψ' x = ψ x) → w.Maps y j k → (Z j).map (op (ψ' y)) ≤ Z k
  free (j) : ∀ X ∈ 𝒳, next.rel (Z j ⊓ sub X) = w.z j * W.rel X
  sum (i) : ∀ X ∈ 𝒳, next.rel ((sub (ψ (w.y i)).range ⊔ Z (w.target i)) ⊓ sub X) = w.s i * W.rel X
  rank (i) : ∀ X ∈ 𝒳, next.rel (Z (w.target i) ⊔ sub (X.map (ψ (w.y i)))) = next.rel (Z (w.target i)) + (w.s i - w.z (w.target i)) * W.rel X

inductive Slot | top | base (j : w.J) | sum (i : w.I) | pre (i : w.I)

def size : w.Slot → ℝ
  | .top => 1
  | .base j => w.z j
  | .sum i => w.s i
  | .pre i => 1 - w.s i + w.z (w.target i)

inductive Rel : K → w.Slot → w.Slot → w.Slot → w.Slot → Prop
  | maps {y j k} : w.Maps y j k → Rel y (.base j) (.base k) (.base j) (.base k)
  | sum (i) : Rel (w.y i) .top (.base (w.target i)) (.pre i) (.sum i)

variable {w}

theorem rel_comap {W : Values} (f : W.End) (X Z : W.Sub) : W.rel (Z.comap f ⊓ X) + W.rel (Z ⊔ X.map f) = W.rel X + W.rel Z := by
  have e (X : W.Sub) : W.rel (X ⊓ f.ker) + W.rel (X.map f) = W.rel X := by
    simp only [Values.rel, ← add_div, ← ENNReal.toReal_add (W.fin_sub _) (W.fin_sub _), Grand.Lift.moduleLength_ker_add_map]
  have k := e (X ⊓ Z.comap f)
  rw [inf_assoc, inf_of_le_right (LinearMap.ker_le_comap f), ← Submodule.map_inf_eq_map_inf_comap, inf_comm _ Z, inf_comm X (Z.comap f)] at k
  linarith [e X, W.rel_sup_add_inf Z (X.map f)]

noncomputable def ProportionalSubspaces.step {W ψ} (g : Grows W) (h : w.ProportionalSubspaces g.next (g.op.comp ψ) (g.sub '' {X | Stable (range ψ) X})) : Step ∅ (range odd) w.size w.Rel W ψ :=
  let G := g.trans h.toGrows
  have keeps {f y : W.End} (c : Commute y f) (v) : G.op y (G.op f v) = G.op f (G.op y v) := congr($(c.map G.op) v)
  have st (j) {f} (c : ∀ x, Commute (ψ x) f) {v} (m : v ∈ h.Z j) : G.op f v ∈ h.Z j := h.stable j (g.op f) (fun x => (c x).map g.op) ⟨v, m, rfl⟩
  have im (y : W.End) : h.sub (g.op y).range = (G.op y).range := by simpa using! (h.map (g.op y) ⊤).symm
  { next := h.next
    sub := G.sub
    op := G.op.comp (Subring.subtype _)
    Z | .top => ⊤ | .base j => h.Z j | .sum i => (G.op (ψ (w.y i))).range ⊔ h.Z (w.target i) | .pre i => (h.Z (w.target i)).comap (G.op (ψ (w.y i)))
    sub_top := G.sub.map_top'
    sub_bot := G.sub.map_bot'
    rel_sub _ := G.rel _
    exact f X Y _ _ := ⟨(congrArg _ (G.comap f Y)).trans (map_inf G.sub ..).symm, (congrArg (· ⊔ _) (G.map f X)).trans (map_sup G.sub ..).symm⟩
    free t X s := by
      have m := mem_image_of_mem g.sub (a := {X | Stable (range ψ) X}) s
      rw [← g.rel X]
      obtain _ | j | i | i := t
      · exact (congrArg _ (top_inf_eq _)).trans ((h.rel _).trans (one_mul _).symm)
      · exact h.free j _ m
      · exact (congrArg (fun x => h.next.rel ((x ⊔ _) ⊓ _)) (im _).symm).trans (h.sum i _ m)
      have := rel_comap (h.op (g.op.comp ψ (w.y i))) (h.sub (g.sub X)) (h.Z (w.target i))
      rw [h.map, h.rank i _ m, h.rel] at this
      exact (eq_sub_of_add_eq this).trans (by rw [size]; ring)
    stable t f c v m := by
      obtain _ | j | i | i := t
      · trivial
      · exact st j c m
      · obtain ⟨_, ⟨a, rfl⟩, b, k, rfl⟩ := Submodule.mem_sup.1 m
        exact Submodule.mem_sup.2 ⟨_, ⟨_, keeps (c _) a⟩, _, st _ c k, (map_add ..).symm⟩
      · exact Submodule.mem_comap.2 (keeps (c _) v ▸ st _ c m)
    rule ψ' y a b c d f same _ r e := by
      rw [RingHom.comp_apply, Subring.subtype_apply, e]
      obtain m | i := r
      · exact ⟨inf_eq_left.2 (Submodule.map_le_iff_le_comap.1 (h.maps (g.op.comp ψ') (fun x o => congrArg g.op (same x o)) m)),
          sup_eq_right.2 (h.maps (g.op.comp ψ') (fun x o => congrArg g.op (same x o)) m)⟩
      · rw [same _ (w.lies i)]; exact ⟨top_inf_eq _, congrArg (· ⊔ _) (Submodule.map_top _)⟩ }

theorem exists_odd {x : K} (o : Lies {home} (QuaternionForms.img x)) : ∃ e : K, e * e = e ∧ Lies (range odd) e ∧ QuaternionForms.img e = QuaternionForms.img x ∧ ‖e‖ = ‖x‖ := by
  obtain ⟨y, e⟩ := OpField.regular x
  obtain ⟨m, fix, out⟩ := Grand.Lift.exists_fix (countable_singleton home) countable_empty
  refine ⟨moveHom m (x * y), by rw [← map_mul, ← mul_assoc, e], (Grand.Lift.lies_range ..).mono (range_subset_iff.2 fun t => ?_), ?_, (RamanujanBound.norm_ringHom ..).trans (rank_mul_quasi e)⟩
  · exact (em _).elim (fun k => ⟨_, ((fix t k).trans k).symm⟩) (out t · |>.1)
  obtain ⟨S, c, l⟩ := exists_lies (x * y)
  obtain ⟨g, k⟩ := Site.exists_extend (c.insert home) m.injective.injOn
  rw [moveHom_apply, move_eq m l fun _ n => k _ (.inr n), ← RIdeal.copy_img, show QuaternionForms.img (x * y) = QuaternionForms.img x from img_eq_img.2 ⟨⟨y, rfl⟩, _, e.symm⟩]
  exact o.fixed fun t n => (k _ (.inl n)).trans (fix t n)

theorem exists_copy [Algebra ℚ K] (h : ∀ W ψ, ∃ g : Grows W, Nonempty (w.ProportionalSubspaces g.next (g.op.comp ψ) (g.sub '' {X | Stable (range ψ) X}))) :
    ∃ (C : Copy K) (e : w.J → C.L), (∀ j, e j * e j = e j ∧ Lies (range odd) (e j)) ∧ (∀ {y j k}, w.Maps y j k → e k ∣ C.T y * e j) ∧
      ∀ i, ∃ v, ‖v‖ = w.s i ∧ QuaternionForms.img (C.T (w.y i)) ⊔ QuaternionForms.img (e (w.target i)) = QuaternionForms.img v := by
  obtain ⟨E⟩ := Grand.Lift.nonempty_extension fun W ψ => (h W ψ).choose_spec.some.step
  let i : K →+* Grand.Lift.across ∅ (range odd) := (RingHom.id K).codRestrict _ fun _ _ => False.elim
  choose e idem o eq _ using fun j => exists_odd (E.lies_e home (.base j))
  refine ⟨⟨E.K', E.j, (E.T home).comp i, fun c => (E.const _ (i _) ((lies_ev c).mono Grand.Variety.disjoint_halves.subset_compl_right)).trans (Grand.Variety.map_ev ..),
    fun o => (E.lies home (i _) o).mono (insert_subset (.inl ⟨_, rfl⟩) subset_union_right)⟩, e, fun j => ⟨idem j, o j⟩, fun {y j k} m => ?_, fun t => ⟨_, E.norm_e home (.sum t), ?_⟩⟩
  · exact (img_eq_img.1 (eq k)).2.trans ((img_le_img.1 (sup_eq_right.1 (E.rule home (x := i y) (.maps m)))).trans (mul_dvd_mul_left _ (img_eq_img.1 (eq j)).1))
  rw [← E.rule home (x := i (w.y t)) (.sum t), eq]
  exact congrArg (· ⊔ _) (Eq.symm <| img_eq_img.2 ⟨Dvd.intro _ rfl, (isUnit_iff_rank.2 (E.norm_e home .top)).mul_right_dvd.2 dvd_rfl⟩)

end Wish

end Copy

end FormsAsCovers.Summit.Near
