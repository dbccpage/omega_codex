import Gln.GaussianModel.Foundations.Lines.Isomorphisms.ScaledMaps

noncomputable section
namespace GaussianFoundations.Lines.Isom
open Space.Sub Galois
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {E F E' F' S S' : Space Ω} {J J' : Type}
  {K T : Ind Ω J} {K' T' : Ind Ω J'}

private theorem distrib {α} [Lattice α] [IsModularLattice α] {a b c : α} (h : (a ⊔ b) ⊓ c = a ⊓ c ⊔ b ⊓ c) : a ⊓ (b ⊔ c) ≤ a ⊓ b ⊔ a ⊓ c := by
  have : a ⊓ (b ⊔ c) ≤ b ⊔ a ⊓ c := by
    grw [inf_comm, inf_le_inf_left _ (le_sup_left : a ≤ a ⊔ b), sup_inf_assoc_of_le _ le_sup_right, inf_comm c, h]; order
  exact (le_inf inf_le_left this).trans (inf_sup_assoc_of_le b inf_le_left).ge

theorem tens_inf_sup (P K : Ind Ω J) (P' K' : Ind Ω J') :
    P.tens P' ⊓ (K.tens ⊤ ⊔ .tens ⊤ K') ≤ (P ⊓ K).tens P' ⊔ P.tens (P' ⊓ K') := by
  have a := distrib (a := P.tens ⊤) (b := K.tens ⊤) (c := .tens ⊤ K') (by simp [← Ind.sup_tens, Ind.tens_inf_tens])
  have b := distrib (a := P.tens P') (b := P.tens K') (c := (P ⊓ K).tens ⊤) (by simp [← Ind.tens_sup, Ind.tens_inf_tens])
  simp only [Ind.tens_inf_tens, inf_top_eq, top_inf_eq, inf_idem, ← inf_assoc] at a b
  rw [sup_comm, sup_comm (P.tens _)] at b
  exact le_trans (le_inf inf_le_left (le_trans (by gcongr; simp) a)) b

structure Presents (E : Space Ω) (f : E.I → J) (K T : Ind Ω J) : Prop where
  injective : f.Injective
  inf : E.top.push f ⊓ K = E.bot.push f
  sup : K ⊔ E.top.push f = T

def Joins (K : Ind Ω J) (f : E.I → J) (g : F.I → J) (φ : E.Sub → F.Sub) : Prop := ∀ X Y, K ⊔ X.1.push f = K ⊔ Y.1.push g ↔ φ X = Y

namespace Presents
variable {f : E.I → J} {g : F.I → J} {f' : E'.I → J'} {g' : F'.I → J'}

theorem refl (E : Space Ω) : Presents E id E.bot E.top := ⟨fun _ _ => id, by simp [E.le], by simp [E.le]⟩

variable (p : Presents E f K T) (q : Presents F g K T) (p' : Presents E' f' K' T') (q' : Presents F' g' K' T')
include p

theorem le : K ≤ T := p.sup ▸ le_sup_left
theorem push_le (X : E.Sub) : X.1.push f ≤ T := p.sup ▸ le_sup_of_le_right (Ind.push_mono f X.2.2)

theorem pull : E.top ⊓ K.pull f = E.bot := by simpa only [Ind.pull_inf, Ind.pull_push p.injective] using congrArg (Ind.pull f) p.inf

theorem excess (X Y : E.Sub) : (K ⊔ X.1.push f).excess (K ⊔ Y.1.push f) = X.excess Y := by
  rw [Ind.isExcess.sup_eq, Ind.isExcess.of_le (le_sup_of_le_right le_sup_left), zero_add, Ind.excess_push, sup_comm, Ind.pull_push_sup,
    ← Ind.isExcess.inf_right, Space.Sub.excess, ← Ind.isExcess.inf_right _ Y.1]
  conv_lhs => rw [← inf_eq_left.2 X.2.2, inf_assoc, inf_comm E.top, sup_inf_assoc_of_le _ Y.2.2, inf_comm (K.pull f), p.pull]
  rw [inf_eq_left.2 X.2.2, sup_eq_left.2 Y.2.1]

include q in
theorem exists_eq (Y : F.Sub) : ∃ X : E.Sub, K ⊔ X.1.push f = K ⊔ Y.1.push g :=
  ⟨⟨E.top ⊓ (K ⊔ Y.1.push g).pull f, by rw [← p.pull]; gcongr; simp, inf_le_left⟩, by
    rw [Ind.push_inf_pull, ← sup_inf_assoc_of_le _ le_sup_left, p.sup, inf_eq_right]; exact sup_le q.le (q.push_le Y)⟩

include q in
theorem exists_joins : ∃ e : E.Sub ≃o F.Sub, Scaled 1 e ∧ Joins K f g e := by
  choose φ v using q.exists_eq p
  have inj {X Y : F.Sub} (e : K ⊔ X.1.push g = K ⊔ Y.1.push g) : X = Y := by
    simp [le_antisymm_iff (a := X), ← isExcess.eq_zero, ← q.excess, e, Ind.isExcess.of_le]
  have exc X Y : (φ X).excess (φ Y) = X.excess Y := by rw [← q.excess, v, v, p.excess]
  have j : Joins K f g φ := fun X Y => ⟨fun e => inj ((v X).trans e), fun e => e ▸ (v X).symm⟩
  exact ⟨.ofSurjective (.ofMapLEIff φ (by simp [← isExcess.eq_zero, exc])) fun Y => (p.exists_eq q Y).imp fun _ => (j ..).1, .of_orderIso _ exc, j⟩

include p'

theorem bot_le : (E.bot.tens E'.top ⊔ E.top.tens E'.bot).push (Prod.map f f') ≤ K.tens T' ⊔ T.tens K' := by
  simp only [Ind.push_sup, Ind.push_tens, ← p.inf, ← p'.inf]
  exact sup_le_sup (Ind.tens_mono inf_le_right (p'.push_le ⊤)) (Ind.tens_mono (p.push_le ⊤) inf_le_right)

theorem tens : Presents (E.tens E') (Prod.map f f') (K.tens T' ⊔ T.tens K') (T.tens T') := by
  refine ⟨p.injective.prodMap p'.injective, le_antisymm ?_ (le_inf (Ind.push_mono _ (E.tens E').le) (p.bot_le p')), ?_⟩ <;>
    simp only [Space.tens, Ind.push_sup, Ind.push_tens]
  · rw [← p.inf, ← p'.inf]; exact le_trans (by gcongr <;> simp) (tens_inf_sup _ K _ K')
  · simp only [← p.sup, ← p'.sup, Ind.sup_tens, Ind.tens_sup]; order

theorem push_tens (X : E.Sub) (X' : E'.Sub) : K.tens T' ⊔ T.tens K' ⊔ (X.tens X').1.push (Prod.map f f') =
    K.tens T' ⊔ T.tens K' ⊔ (K ⊔ X.1.push f).tens (K' ⊔ X'.1.push f') := by
  rw [val_tens, Ind.push_sup, ← sup_assoc, sup_eq_left.2 (p.bot_le p'), Ind.push_tens, Ind.sup_tens, Ind.tens_sup (X.1.push f)]
  have a := Ind.tens_mono (le_refl K) (sup_le p'.le (p'.push_le X'))
  have b := Ind.tens_mono (p.push_le X) (le_refl K')
  order

include q q' in
theorem exists_tens {φ ψ} (h : Joins K f g φ) (h' : Joins K' f' g' ψ) :
    ∃ Φ, IsTens 1 1 φ ψ Φ ∧ Joins (E := E.tens E') (F := F.tens F') (K.tens T' ⊔ T.tens K') (Prod.map f f') (Prod.map g g') Φ :=
  let ⟨Φ, s, j⟩ := (p.tens p').exists_joins (q.tens q')
  ⟨Φ, ⟨by simpa, fun X Y => (j ..).1 <| (p.push_tens p' ..).trans <| by rw [(h ..).2 rfl, (h' ..).2 rfl]; exact (q.push_tens q' ..).symm⟩, j⟩

end Presents

variable (g : Space.Iso E F) (g' : Space.Iso E' F')

private theorem presents {f : E.I → J} {B : Ind Ω J} (i : f.Injective) (d : Disjoint (Ind.push f ⊤) B)
    (a : K ⊓ (E.top.push f ⊔ B) = E.bot.push f ⊔ B) (b : K ⊔ (E.top.push f ⊔ B) = T) : Presents E f K T := by
  have l := Ind.push_mono f E.le
  have := sup_inf_assoc_of_le B l
  rw [(d.mono_left (Ind.push_mono f (le_top (a := E.top)))).symm.eq_bot, sup_bot_eq] at this
  exact ⟨i, by order, by order⟩

theorem presents_left : Presents E Sum.inl g.graph.1 (E.sum F).top := by
  refine presents Sum.inl_injective ((Ind.isCompl_push (Ω := Ω) Set.isCompl_range_inl_range_inr).1.mono_right (Ind.push_mono _ (le_top (a := F.bot)))) ?_ ?_
  · simpa [val_inl, Space.sum] using congrArg (·.1) g.left.inf_eq_bot
  · simpa [val_inl] using congrArg (·.1) g.left.sup_eq_top

theorem presents_right : Presents F Sum.inr g.graph.1 (E.sum F).top := by
  refine presents Sum.inr_injective ((Ind.isCompl_push (Ω := Ω) Set.isCompl_range_inl_range_inr.symm).1.mono_right (Ind.push_mono _ (le_top (a := E.bot)))) ?_ ?_
  · simpa [val_inr, sup_comm, Space.sum] using congrArg (·.1) g.right.inf_eq_bot
  · simpa [val_inr, sup_comm] using congrArg (·.1) g.right.sup_eq_top

def act : E.Sub ≃o F.Sub := ((presents_left g).exists_joins (presents_right g)).choose

theorem act_spec : Scaled 1 (act g) ∧ Joins g.graph.1 Sum.inl Sum.inr (act g) := ((presents_left g).exists_joins (presents_right g)).choose_spec

theorem val_sup_induce (X : E.Sub) {Z} (l : Z ≤ E.top) : (X ⊔ E.induce Z).1 = X.1 ⊔ Z := by
  rw [val_sup, val_induce l, ← sup_assoc, sup_eq_left.2 X.2.1]

theorem takes_iff {X Y} : g.Takes X Y ↔ act g X = Y := by
  rw [← (act_spec g).2, ← val_sup_induce _ ((presents_left g).push_le X), ← val_sup_induce _ ((presents_right g).push_le Y)]
  exact Space.Sub.ext_iff

theorem acts_act : Acts 1 (act g) := ⟨(act_spec g).1, fun P =>
  let ⟨Φ, h, _⟩ := (presents_left g).exists_tens (presents_right g) (.refl P) (.refl P) (ψ := id) (act_spec g).2 fun X Y => by
    simp [sup_eq_right.2 X.2.1, sup_eq_right.2 Y.2.1, Space.Sub.ext_iff]
  ⟨Φ, by simpa using h.1, h.tens⟩⟩

theorem exists_tensTakes : ∃ Φ, IsTens 1 1 (act g) (act g') Φ ∧ ∀ X Y, g.TensTakes g' X Y ↔ Φ X = Y := by
  obtain ⟨Φ, h, j⟩ := (presents_left g).exists_tens (presents_right g) (presents_left g') (presents_right g') (act_spec g).2 (act_spec g').2
  refine ⟨Φ, h, fun X Y => Iff.trans ?_ (j X Y)⟩
  have e : (g.graph.tens ⊤ ⊔ tens ⊤ g'.graph).1 = g.graph.1.tens (E'.sum F').top ⊔ (E.sum F).top.tens g'.graph.1 := by
    have a := Ind.tens_mono g.graph.2.1 (le_refl (E'.sum F').top)
    have b := Ind.tens_mono (le_refl (E.sum F).top) g'.graph.2.1
    have k {α} [Lattice α] {a b c : α} (l : a ≤ b ⊔ c) : a ⊔ b ⊔ (a ⊔ c) = b ⊔ c := by order
    simp only [val_sup, val_tens, val_top]; exact k (sup_le_sup a b)
  rw [Space.Iso.TensTakes, Space.Sub.ext_iff, val_sup_induce _ (((presents_left g).tens (presents_left g')).push_le X),
    val_sup_induce _ (((presents_right g).tens (presents_right g')).push_le Y), e]

theorem exists_iso_map (j : SitedFieldEmbedding Ω Ω') (Γ : (((E.tens S).sum (F.tens S')).map j).Sub) (l : IsCompl Γ ((inl ⊤).map j))
    (r : IsCompl Γ ((inr ⊤).map j)) : ∃ h : Space.Iso ((E.map j).tens (S.map j)) ((F.map j).tens (S'.map j)), ∀ (X : E.Sub) (Y : F.Sub),
      h.Takes ((X.map j).tens ⊤) ((Y.map j).tens ⊤) ↔ Γ ⊔ (X.tens ⊤).inl.map j = Γ ⊔ (Y.tens ⊤).inr.map j := by
  have cast {G G' : Space Ω'} (e : G = G') : ∃ c : G.Sub ≃o G'.Sub, ∀ X Y, HEq X.1 Y.1 → Y = c X := by
    subst e; exact ⟨.refl _, fun _ _ h => ext h.eq.symm⟩
  obtain ⟨c, v⟩ := cast (show ((E.tens S).sum (F.tens S')).map j = ((E.map j).tens (S.map j)).sum ((F.map j).tens (S'.map j)) by
    simp only [Space.map_sum, Space.map_tens])
  have a (X : E.Sub) : ((X.map j).tens ⊤).inl = c ((X.tens ⊤).inl.map j) := v _ _ (heq_of_eq (by
    simp only [val_map, val_inl, val_tens, val_top]; simp [Space.tens, Space.map]))
  have b (X : F.Sub) : ((X.map j).tens ⊤).inr = c ((X.tens ⊤).inr.map j) := v _ _ (heq_of_eq (by
    simp only [val_map, val_inr, val_tens, val_top]; simp [Space.tens, Space.map]))
  refine ⟨⟨c Γ, ?_, ?_⟩, fun X Y => by simp only [Space.Iso.Takes, a, b, ← c.map_sup, c.injective.eq_iff]⟩
  · convert c.isCompl l; simpa using a ⊤
  · convert c.isCompl r; simpa using b ⊤

theorem _root_.GaussianFoundations.Lines.Flags.Iso.exists_map {A A' : Flags Ω} (g : A.Iso A') (j : SitedFieldEmbedding Ω Ω') :
    ∃ h : (A.map j).Iso (A'.map j), h.S = g.S.map j ∧ h.S' = g.S'.map j ∧ ∀ a b, h.Takes (fun c => map (a c) j) (fun c => map (b c) j) ↔ g.Takes a b := by
  have compl {Z} (h : IsCompl g.iso.graph Z) : IsCompl (g.iso.graph.map j) (Z.map j) :=
    .of_eq (by simp [← Space.Sub.map_inf, h.inf_eq_bot]) (by simp [← Space.Sub.map_sup, h.sup_eq_top])
  obtain ⟨h, e⟩ := exists_iso_map j _ (compl g.iso.left) (compl g.iso.right)
  simp only [← Space.Sub.map_sup, map_inj] at e
  exact ⟨⟨⟨_, _, ⟨g.spectators.1.map j, g.spectators.2.map j⟩, h, fun _ => (e ..).2 (g.deg _)⟩, fun _ => (e ..).2 (g.x _), fun _ => (e ..).2 (g.m _)⟩,
    rfl, rfl, fun _ _ => forall_congr' fun _ => e ..⟩

end GaussianFoundations.Lines.Isom
