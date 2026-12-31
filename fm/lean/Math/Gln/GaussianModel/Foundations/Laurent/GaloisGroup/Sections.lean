import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Defs

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter MeasureTheory Label
open scoped Pointwise
variable {R R' : Type} [OpField R] [OpField R'] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {T U V γ : Type*} [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]
  [MeasurableSpace U] [MeasurableSpace V] [MulAction Sym γ] {z : γ} {g : Sym}
set_option linter.unusedSectionVars false

namespace Label
variable {c : Label R G} {s s' : Label R T} {P : Label R U} (φ : R →ₒ R')

theorem exists_preimage {v : Label R' U} (h : v.In (range φ)) : ∃ u : Label R U, u.image φ = v := by
  choose e h using h
  exact ⟨⟨e, v.law, fun a b => φ.injective (by simp [h, v.mul a b]), fun a => φ.injective (by simp [h, v.compl a]),
    fun a => by rw [← φ.rank_map, h, v.rank a], fun a => φ.injective (by simp [h, v.junk a])⟩, ext fun _ _ => h _⟩

theorem exists_preimageOn {v : Frame →[Sym] Label R' U} (h : ∀ a, (v a).In (range φ)) : ∃ u, imageOn u φ = v := by
  choose u e using fun a => exists_preimage φ (h a)
  exact ⟨⟨u, fun g a => (image_inj φ).1 (by rw [← smul_image, e, e, map_smul]; rfl)⟩, MulActionHom.ext e⟩

theorem map_mul_right_inj {x y : G} {m k} : c.map (· * x) m = c.map (· * y) k ↔ x = y := by simp [map_eq_map]

theorem map_smul_inj [StandardBorelSpace T] {x y : T} {m k} : c.map (· • x) m = c.map (· • y) k ↔ x = y := by simp [map_eq_map]

@[simp] theorem map_act_map {f : U → G} {h : U → T} {m k} : (P.map f m).act (P.map h k) = P.map (fun t => f t • h t) (m.smul k) := by simp [act]
@[simp] theorem image_act [StandardBorelSpace T] : (c.act s).image φ = (c.image φ).act (s.image φ) := by simp [act]
@[simp] theorem smul_act [StandardBorelSpace T] : g • c.act s = (g • c).act (g • s) := by simp [act]
@[simp] theorem act_eq_mul {d : Label R G} : c.act d = c * d := rfl
theorem act_const (t : T) : c.act (const R t) = c.map (· • t) := by simpa [map_const] using map_act_map (P := c) (f := (·)) (h := fun _ => t) (m := measurable_id) (k := measurable_const)
theorem const_act (x : G) : (const R x).act s = s.map (x • ·) := by simpa [map_const] using map_act_map (P := s) (h := (·)) (f := fun _ => x) (k := measurable_id) (m := measurable_const)
@[simp] theorem one_act : (1 : Label R G).act s = s := by simp [one_def, const_act]
theorem act_apart [StandardBorelSpace T] (h : c ⫫ z) (k : s ⫫ z) : c.act s ⫫ z := h.of₂ k (by simp +contextual)
theorem Commute.act_right (h : P.Commute c) (k : P.Commute s) : P.Commute (c.act s) := (h.pair_right k).map_right
theorem in_act {S : AddSubgroup R} (cl : IsClosed (S : Set R)) (h : ∀ A B, c A * s B ∈ S) : (c.act s).In S := (in_pair cl h).map

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply Label.act_apart)

theorem isAct_iff : c.IsAct s s' ↔ c.Commute s ∧ c.act s = s' := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
@[simp] theorem isAct_image [StandardBorelSpace T] : (c.image φ).IsAct (s.image φ) (s'.image φ) ↔ c.IsAct s s' := by simp [isAct_iff, ← image_act]
@[simp] theorem isAct_iff_isMul {d e : Label R G} : c.IsAct d e ↔ IsMul c d e := by simp [isAct_iff, isMul_iff]

theorem IsAct.exists_joint [StandardBorelSpace T] (h : c.IsAct s s') :
    ∃ P : Label R (G × T), P.map Prod.fst = c ∧ P.map Prod.snd = s ∧ P.map (fun p => p.1 • p.2) = s' := by
  obtain ⟨P, rfl, rfl⟩ := h.commute.exists_pair; exact ⟨P, rfl, rfl, by simp [← h.eq]⟩

theorem isAct_iff_apply [TopologicalSpace T] [PolishSpace T] [BorelSpace T] [ContinuousSMul G T] : c.IsAct s s' ↔
    c.Commute s ∧ ∀ A B C, MeasurableSet A → MeasurableSet B → MeasurableSet C → A • B ⊆ C → c A * s B * s' C = c A * s B := by
  refine ⟨fun h => ⟨h.1, fun A B C a b m l => ?_⟩, fun ⟨h, k⟩ => ⟨h, eq_of_open fun C o => ?_⟩⟩
  · obtain ⟨P, rfl, rfl, rfl⟩ := h.exists_joint
    rw [← P.apply_prod a b, map_apply _ m, P.mul (a.prod b) (m.preimage (by fun_prop)), inter_eq_left.2]
    exact fun p q => l (smul_mem_smul q.1 q.2)
  obtain ⟨P, rfl, rfl⟩ := h.exists_pair
  rw [map_act_map, map_apply _ o.measurableSet]
  refine P.mem_of_local (S := (AddMonoidHom.mulRight (s' C)).eqLocus (.id R)) (isClosed_eq (continuous_mul_const _) continuous_id) fun p m => ?_
  obtain ⟨A, B, a, b, x, y, l⟩ := isOpen_prod_iff.1 (o.preimage continuous_smul) p.1 p.2 m
  refine ⟨_, (a.prod b).mem_nhds ⟨x, y⟩, fun D i d => show P D * s' C = P D from ?_⟩
  rw [← inter_eq_left.2 (i.trans inter_subset_right), ← P.mul d (a.prod b).measurableSet, mul_assoc, P.apply_prod a.measurableSet b.measurableSet,
    k A B C a.measurableSet b.measurableSet o.measurableSet (smul_subset_iff.2 fun _ x _ y => l (mk_mem_prod x y))]

end Label

namespace Cover
variable {Y Y' : Cover R G} {Z : Cover R H} {u : Frame →[Sym] Label R G} {s s' : Frame →[Sym] Label R T} {a b : Frame} {m : Link R G}

theorem _root_.GaussianFoundations.Laurent.Link.exists_preimage (φ : R →ₒ R') {n : Link R' G} (h : ∀ a b, a ⫫ b → (n a b).In (range φ)) : ∃ m : Link R G, m.image φ = n := by
  obtain ⟨a, f⟩ := Frame.exists_fresh (default : Frame)
  obtain ⟨c, e⟩ := Label.exists_preimage φ (h _ _ f)
  obtain ⟨m, rfl⟩ := Link.exists_apply f (u := c) fun g x y => (Label.image_inj φ).1 (by rw [← smul_image, e, n.smul, x, y])
  exact ⟨m, Link.ext_at f e⟩

theorem exists_preimage (φ : R →ₒ R') {X : Cover R' G} (h : ∀ a b, a ⫫ b → (X a b).In (range φ)) : ∃ Y : Cover R G, Y.image φ = X :=
  let ⟨m, e⟩ := Link.exists_preimage φ h; ⟨⟨m, (Link.comp_image φ).1 (e ▸ X.comp)⟩, toLink_inj.1 e⟩

@[simp] theorem image_inj (φ : R →ₒ R') : Y.image φ = Y'.image φ ↔ Y = Y' := by simp [← toLink_inj]

@[simp] theorem isIso_image (φ : R →ₒ R') : (Y.image φ).IsIso (Y'.image φ) (m.image φ) ↔ Y.IsIso Y' m :=
  ⟨fun h => ⟨(Link.comp_image φ).1 h.1, (Link.comp_image φ).1 h.2⟩, fun h => h.image φ⟩

@[simp] theorem solves_image (φ : R →ₒ R') : (Y.image φ).Solves (imageOn u φ) ↔ Y.Solves u := by simp [Solves, ← Label.image_inv, ← Label.image_mul]
@[simp] theorem isSection_image [StandardBorelSpace T] (φ : R →ₒ R') : (Y.image φ).IsSection (imageOn s φ) ↔ Y.IsSection s := by simp [IsSection]
theorem Solves.image (h : Y.Solves u) (φ : R →ₒ R') : (Y.image φ).Solves (imageOn u φ) := by simpa
theorem IsSection.image [StandardBorelSpace T] (h : Y.IsSection s) (φ : R →ₒ R') : (Y.image φ).IsSection (imageOn s φ) := by simpa

@[simp] theorem isSection_iff_solves : Y.IsSection u ↔ Y.Solves u :=
  ⟨fun h _ _ ab => (isAct_iff_isMul.1 (h ab)).div_right.eq.symm, fun h _ _ ab => isAct_iff_isMul.2 (h.isMul ab)⟩

theorem Solves.exists_joint (h : Y.Solves u) (ab : a ⫫ b) :
    ∃ P : Label R (G × G), u a = P.map Prod.fst ∧ u b = P.map Prod.snd ∧ Y a b = P.map fun p => p.1 * p.2⁻¹ := by
  obtain ⟨P, x, y⟩ := (Apart.labels (by apart : u a ⫫ u b)).exists_pair; exact ⟨P, by simp [h ab, ← x, ← y]⟩

theorem Solves.isSection (h : Y.Solves u) (t : T) : Y.IsSection (mapOn u (· • t)) := fun a b ab => by
  obtain ⟨P, e⟩ := h.exists_joint ab; simp [e, isAct_iff, mul_smul]

theorem Solves.translate (h : Y.Solves u) (t : G) : Y.Solves (mapOn u (· * t)) := isSection_iff_solves.1 (h.isSection t)

theorem Solves.push (h : Y.Solves u) (π : G →ₜ* H) : (Y.push π).Solves (mapOn u π π.continuous.measurable) := fun a b ab => by
  obtain ⟨P, e⟩ := h.exists_joint ab; simp [e]

def _root_.GaussianFoundations.Laurent.Label.pairOn (u : Frame →[Sym] Label R G) (v : Frame →[Sym] Label R H) : Frame →[Sym] Label R (G × H) :=
  ⟨fun a => (u a.fst).pair (v a.snd), fun g a => by simp [← map_smul]⟩

@[simp] theorem _root_.GaussianFoundations.Laurent.Label.pairOn_apply (v : Frame →[Sym] Label R H) : pairOn u v a = (u a.fst).pair (v a.snd) := rfl

theorem Solves.prod {v} (h : Y.Solves u) (k : Z.Solves v) : (Y.prod Z).Solves (pairOn u v) := isSection_iff_solves.1 fun a b ab => by
  rw [isAct_iff_isMul, toLink_prod, Link.prod_apply ab]
  apply (h.isMul (by apart)).pair (k.isMul (by apart)) <;> exact Apart.labels (by apart)

variable [StandardBorelSpace T]

theorem IsSection.commute_left (h : Y.IsSection s) (ab : a ⫫ b) : (Y a b).Commute (s a) := by simpa using inv_commute.2 (h ab.symm).commute

theorem IsSection.commute [MulAction G U] [MeasurableSMul₂ G U] {r : Frame →[Sym] Label R U} (h : Y.IsSection s) (k : Y.IsSection r) (a) :
    (s a).Commute (r a) := by
  obtain ⟨b, f⟩ := Frame.exists_fresh a
  exact (k f.symm).eq ▸ (h.commute_left f.symm).symm.act_right (Apart.labels (by apart))

theorem IsSection.map [MulAction H U] [MeasurableSMul₂ H U] (h : Y.IsSection s) (π : G →ₜ* H) {f : T → U} (m) (e : ∀ g t, f (g • t) = π g • f t) :
    (Y.push π).IsSection (mapOn s f m) := fun a b ab => by
  obtain ⟨P, x, y, z⟩ := (h ab).exists_joint; simp [← x, ← y, ← z, isAct_iff, e]

theorem IsSection.exists_point (h : Y.IsSection s) (k : Y.Solves u) : ∃ t : T, ∀ a, s a = (u a).map (· • t) := by
  have cm := (isSection_iff_solves.2 k).commute h
  have e {a b : Frame} (ab : a ⫫ b) : (u a)⁻¹.act (s a) = (u b)⁻¹.act (s b) := by
    obtain ⟨P, x, y, z⟩ := exists_triple (u := u a) (Apart.labels (by apart)) (Apart.labels (by apart)) (cm b)
    simp [← (h ab).eq, k ab, ← x, ← y, ← z, mul_smul]
  have e a b : (u a)⁻¹.act (s a) = (u b)⁻¹.act (s b) := by
    obtain ⟨c, f⟩ := Frame.exists_fresh (a, b); rw [apart_prod] at f; exact (e f.1).symm.trans (e f.2)
  obtain ⟨t, q⟩ := Label.exists_const (u := (u default)⁻¹.act (s default)) fun g => by simpa using e (g • default) default
  refine ⟨t, fun a => ?_⟩
  obtain ⟨P, x, y⟩ := (cm a).exists_pair
  rw [← act_const, ← q, e _ a]; simp [← x, ← y]

end Cover
end GaussianFoundations.Laurent
