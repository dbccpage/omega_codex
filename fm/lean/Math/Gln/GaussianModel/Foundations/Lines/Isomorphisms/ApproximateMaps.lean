import Gln.GaussianModel.Foundations.Lines.Isomorphisms.Action
import Gln.GaussianModel.Foundations.Classes.LinearRelations
import Gln.GaussianModel.Foundations.Galois.ConstantFieldAxioms

noncomputable section
namespace GaussianFoundations.Lines.Isom
open Lin.Sub Galois Filter
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {E F G : Space Ω} {α J ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {ε η : ℝ}
  {f : ι → E.I} {g : κ → F.I}

theorem place_elim {M : Type} [AddCommGroup M] (f : ι → J) (g : κ → J) (x : ι → M) (y) : place (Sum.elim f g) (Sum.elim x y) = place f x + place g y := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  simp [place_apply]

def Fits (f : ι → E.I) (X : E.Sub) : Prop := X.1 ≤ E.bot ⊔ .of f ⊤

theorem eventually_fits {X : E.Sub} (h : X.IsSpace) : ∀ᶠ s : Finset E.I in atTop, Fits (Subtype.val : s → _) X :=
  let ⟨s, l⟩ := Space.Sub.isSpace_iff.1 h
  (eventually_ge_atTop s).mono fun _ k => l.trans (sup_le_sup_left (by simpa [Ind.on] using (⊤ : Ind Ω E.I).monotone_of k) _)

namespace Fits
variable {X : E.Sub} (h : Fits f X)
include h

theorem le : X.1 ≤ E.bot ⊔ .of f (X.1.part f) := by rw [Ind.of_part, inf_comm, ← sup_inf_assoc_of_le _ X.2.1]; exact le_inf h le_rfl

theorem part_sup (Y : E.Sub) : (Y ⊔ X).1.part f ≤ Y.1.part f ⊔ X.1.part f := by
  rw [sup_comm (Y.1.part f), ← Ind.part_of_sup]
  exact Ind.part_mono (sup_le le_sup_right (h.le.trans (sup_le (le_sup_of_le_right Y.2.1) le_sup_left))) f

theorem excess (Y : E.Sub) : X.excess Y = .ofReal (exc (X.1.part f) (Y.1.part f)) := Ind.excess_eq_ofReal_excess_part (h.le.trans (sup_le_sup_right Y.2.1 _))

end Fits

variable {X X' : α → E.Sub} {Y Y' : α → F.Sub} {Z : α → G.Sub}

def CoversOn (ε : ℝ) (g : κ → F.I) (f : ι → E.I) (Y : α → F.Sub) (X : α → E.Sub) : Prop := ∃ R : Ω.Sub (κ ⊕ ι),
  exc (R.relImage (F.bot.part g)) (E.bot.part f) ≤ ε ∧ ∀ a, exc ((X a).1.part f) (R.relImage ((Y a).1.part g)) ≤ ε

def Covers (ε : ℝ) (Y : α → F.Sub) (X : α → E.Sub) : Prop :=
  ∀ᶠ t : Finset F.I in atTop, ∀ᶠ s : Finset E.I in atTop, CoversOn ε (Subtype.val : t → _) (Subtype.val : s → _) Y X

theorem CoversOn.trans {e : μ → G.I} : CoversOn ε e g Z Y → CoversOn η g f Y X → CoversOn (ε + η) e f Z X := by
  rintro ⟨R, b, h⟩ ⟨S, b', h'⟩
  refine ⟨S.relComp R, ?_, fun a => ?_⟩
  · grw [relImage_relComp, excess_triangle₄ _ (S.relImage (F.bot.part g)), exc_relImage_le₂, b, b']; simp
  · grw [relImage_relComp, excess_triangle₄ _ (S.relImage ((Y a).1.part g)), exc_relImage_le₂, h, h']; simp [add_comm]

theorem Covers.trans (h : Covers ε Z Y) (k : Covers η Y X) {θ} (e : θ = ε + η := by simp) : Covers θ Z X :=
  e ▸ h.mono fun _ h => let ⟨_, h, k⟩ := (h.and k).exists; k.mono fun _ => h.trans

theorem coversOn_mod (e : E.I → J) (e' : F.I → J) (K : Ind Ω J) (T : E.Sub) (b : F.bot ≤ K.pull e') (d : T.1 ⊓ K.pull e ≤ E.bot)
    (t : ∀ a, X a ≤ T) (l : ∀ a, (X a).1.push e ≤ (Y a).1.push e' ⊔ K) (fit : ∀ a, Fits g (Y a)) : CoversOn 0 g f Y X := by
  have rel y x : (K.part (Sum.elim (e' ∘ g) (e ∘ f))).Rel y x ↔ place (e' ∘ g) y + place (e ∘ f) x ∈ K := by rw [← place_elim]; rfl
  refine ⟨K.part (Sum.elim (e' ∘ g) (e ∘ f)) ⊓ (T.1.part f).comap .snd, (excess_eq_zero₂.2 fun x m => ?_).le, fun a => (excess_eq_zero₂.2 fun x m => ?_).le⟩
  · simp only [mem_relImage, rel_inf, rel, rel_comap_snd] at m
    obtain ⟨y, m, k, t⟩ := m
    refine Ind.part_mono d f ?_
    rw [Ind.part_inf, Ind.part_pull]
    exact ⟨t, (add_mem_cancel_left (Ind.mem_part.1 ((K.part_pull ..).le (Ind.part_mono b g m)))).1 k⟩
  · have : (X a).1.push e ≤ .of (e' ∘ g) ((Y a).1.part g) ⊔ K := by
      grw [l a, Ind.push_mono e' (fit a).le, Ind.push_sup, Ind.push_of, Ind.push_le_iff.2 b]; order
    obtain ⟨y, n, k⟩ := Ind.mem_of_sup.1 ((Ind.part_pull ..).le (Ind.part_mono (Ind.push_le_iff.1 this) f m))
    exact mem_relImage.2 ⟨-y, neg_mem n, rel_inf.2 ⟨(rel ..).2 (by rwa [map_neg, neg_add_eq_sub]), rel_comap_snd.2 (t a m)⟩⟩

theorem CoversOn.sup {T T'} (d : Disjoint T T') (t : ∀ a, Y a ≤ T) (t' : ∀ a, Y' a ≤ T') (fit : ∀ a, Fits f (X' a)) :
    CoversOn 0 g f Y X → CoversOn 0 g f Y' X' → CoversOn 0 g f (fun a => Y a ⊔ Y' a) fun a => X a ⊔ X' a := by
  simp only [CoversOn, (exc_nonneg _ _).ge_iff_eq', excess_eq_zero₂]
  rintro ⟨R, b, h⟩ ⟨R', b', h'⟩
  have sub {R S : Ω.Sub (κ ⊕ ι)} {T Y Z : F.Sub} (r : R ⊓ (T.1.part g).comap .fst ≤ S) (t : Y ≤ T) (z : Y ≤ Z) :
      R.relImage (Y.1.part g) ≤ S.relImage (Z.1.part g) := fun _ m =>
    let ⟨y, m, k⟩ := mem_relImage.1 m; mem_relImage.2 ⟨y, z m, r (rel_inf.2 ⟨k, rel_comap_fst.2 (t m)⟩)⟩
  refine ⟨R ⊓ (T.1.part g).comap .fst ⊔ R' ⊓ (T'.1.part g).comap .fst, fun x m => ?_, fun a => ((fit a).part_sup _).trans <|
    sup_le ((h a).trans (sub le_sup_left (t a) le_sup_left)) ((h' a).trans (sub le_sup_right (t' a) le_sup_right))⟩
  obtain ⟨_, ⟨z, n⟩, rfl⟩ := Lin.Sub.mem_map.1 m
  obtain ⟨u, ⟨r, p⟩, v, ⟨r', p'⟩, rfl⟩ := Lin.Sub.mem_sup.1 n
  have e : (T.1.part g).comap .fst ⊓ (T'.1.part g).comap .fst = ((F.bot.part g).comap .fst : Ω.Sub (κ ⊕ ι)) := by
    rw [← Lin.Sub.comap_inf, ← Ind.part_inf, ← Space.Sub.val_inf, d.eq_bot]; rfl
  have q := e.le ⟨p, (add_mem_cancel_right (H := (T'.1.part g).comap .fst) p').1 (e.ge z).2⟩
  rw [map_add]
  exact add_mem (b ⟨u, ⟨q, r⟩, rfl⟩) (b' ⟨v, ⟨(add_mem_cancel_left q).1 z, r'⟩, rfl⟩)

variable [Finite α]

theorem Covers.sup {T T'} (h : Covers 0 Y X) (h' : Covers 0 Y' X') (d : Disjoint T T') (t : ∀ a, Y a ≤ T) (t' : ∀ a, Y' a ≤ T')
    (s : ∀ a, (X' a).IsSpace) : Covers 0 (fun a => Y a ⊔ Y' a) fun a => X a ⊔ X' a := by
  filter_upwards [h, h'] with _ h h'
  filter_upwards [eventually_all.2 fun a => eventually_fits (s a), h, h'] with _ using CoversOn.sup d t t'

theorem covers_mod (e : E.I → J) (e' : F.I → J) (K : Ind Ω J) (T : E.Sub) (b : F.bot ≤ K.pull e') (d : T.1 ⊓ K.pull e ≤ E.bot)
    (t : ∀ a, X a ≤ T) (l : ∀ a, (X a).1.push e ≤ (Y a).1.push e' ⊔ K) (s : ∀ a, (Y a).IsSpace) : Covers 0 Y X :=
  (eventually_all.2 fun a => eventually_fits (s a)).mono fun _ h => .of_forall fun _ => coversOn_mod e e' K T b d t l h

theorem covers_proj {T K : E.Sub} (d : Disjoint T K) (t : ∀ a, X a ≤ T) (l : ∀ a, X a ≤ X' a ⊔ K) (s : ∀ a, (X' a).IsSpace) : Covers 0 X' X :=
  covers_mod id id K.1 T (by simpa using K.2.1) (by rw [Ind.pull_id]; exact d.le_bot) t (by simp only [Ind.push_id]; exact l) s

theorem covers_swap (rich : (⊤ : SubField Ω).Rich) (p : 0 < ε) (x : ∀ a, (X a).IsSpace) (y : ∀ a, (Y a).IsSpace) :
    Covers ε (fun a => (Y a).tens (X a)) fun a => (X a).tens (Y a) := by
  have := Fintype.ofFinite α
  obtain ⟨Φ, h, e, v⟩ := exists_swap F E
  filter_upwards [eventually_all.2 fun a => eventually_fits ((y a).tens (x a))] with t fit
  have part Z : (Φ Z).1.part (Prod.swap ∘ Subtype.val : t → _) = perm exchange (Z.1.on t) := by
    rw [v, Ind.part_pull, Ind.part_map]; exact (isShift _).eq (on_univ _) fun _ _ => rfl
  refine .of_forall fun s => add_zero ε ▸ CoversOn.trans (F := E.tens F) (g := (Prod.swap ∘ Subtype.val : t → _)) ?_
    (coversOn_mod id id (E.tens F).bot ⊤ (by simp) (by simp) (by simp) (fun _ => le_sup_left) fun a => ?_)
  · let Z (o : Option α) : (F.tens E).Sub := o.elim ⊥ fun a => (Y a).tens (X a)
    obtain ⟨Θ, -, -, -, d⟩ := rich.swaps exchange ∅ (by simp) (by simp) (X := .pi fun o => (Z o).1.on t) trivial ε p
    have pi (U : Option α → Ω.Sub t) : turn Θ (.pi U) = .pi fun o => turn Θ (U o) := by
      ext; simp only [mem_turn, Lin.Sub.mem_pi]
      exact ⟨fun ⟨_, m, k⟩ o => ⟨_, m o, fun _ => k _⟩, fun h => by choose x m k using h; exact ⟨fun p => x p.1 p.2, m, fun _ => k ..⟩⟩
    let R : Ω.Sub (t ⊕ t) := inter fun i : t => Θ.comap (.prod (.pull fun _ => i) (.pull fun _ => i))
    have image U : R.relImage U = turn Θ U := by ext; simp [R, mem_turn, Lin.Sub.Rel]
    rw [pi, Lax.map_pi, dist_pi] at d
    replace d o := (Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ o)).trans d.le
    simp only [← part, ← image] at d
    exact ⟨R, (excess_le_dist₂ ..).trans (by simpa [Z, h.bot] using d none), fun a => (excess_le_dist₂ ..).trans (by simpa [Z, e, dist_comm] using d a)⟩
  · have := Ind.pull_mono (Equiv.prodComm E.I F.I) (Ind.map_mono (shiftEmb Ω exchange.toEmbedding) (fit a))
    rwa [Ind.map_sup, pull_sup, ← v, e, show ((F.tens E).bot.map _).pull _ = _ from (v ⊥).symm, h.bot, Ind.map_of, Lax.map_top, ← Equiv.prodComm_symm, ← Ind.push_equiv, Ind.push_of] at this

theorem inl_bot : (⊥ : E.Sub).inl = (⊥ : (E.sum F).Sub) := by simpa only [iSup_of_empty] using Space.Sub.inl_iSup Empty.elim
theorem inr_bot : (⊥ : F.Sub).inr = (⊥ : (E.sum F).Sub) := by simpa only [iSup_of_empty] using Space.Sub.inr_iSup Empty.elim

theorem part_sum (X : E.Sub) (Y : F.Sub) : (X.inl ⊔ Y.inr).1.part (Sum.map f g) = (X.1.part f).prod (Y.1.part g) := by
  have key {I K ι κ : Type} [Finite ι] [Finite κ] {a : I → E.I ⊕ F.I} {b : K → _} (i : a.Injective) (c : IsCompl (Set.range a) (.range b))
      {X : Ind Ω I} {Y : Ind Ω K} {f : ι → I} {g : κ → K} {x y} (m : place (a ∘ f) x + place (b ∘ g) y ∈ X.push a ⊔ Y.push b) : x ∈ X.part f := by
    have z : ((⊤ : Ind Ω K).push b).pull a = ⊥ := by
      simpa [Ind.pull_inf, Ind.pull_push i, Ind.pull_bot i] using congrArg (Ind.pull a) (Ind.isCompl_push (Ω := Ω) c).inf_eq_bot
    rw [← sup_bot_eq X, ← z, ← Ind.pull_push_sup, Ind.part_pull]
    exact (add_mem_cancel_right (Ind.mem_part.1 <| (Ind.part_pull ..).le (Ind.push_le_iff.1 le_sup_right Ind.mem_top))).1
      (sup_le_sup_left (Ind.push_mono b (le_top (a := Y))) (X.push a) m)
  have e : (X.inl ⊔ Y.inr).1 = X.1.push .inl ⊔ Y.1.push .inr := by
    have a := Ind.push_mono (@Sum.inl _ F.I) X.2.1; have b := Ind.push_mono (@Sum.inr E.I _) Y.2.1
    rw [Space.Sub.val_sup, Space.Sub.val_inl, Space.Sub.val_inr]
    exact (sup_sup_sup_comm ..).trans (congrArg₂ _ (sup_eq_left.2 a) (sup_eq_right.2 b))
  refine rel_ext fun x y => ?_
  rw [rel_prod, e, Lin.Sub.Rel, Ind.mem_part, Sum.map, place_elim]
  exact ⟨fun m => ⟨key Sum.inl_injective Set.isCompl_range_inl_range_inr m,
    key Sum.inr_injective Set.isCompl_range_inl_range_inr.symm (Y := X.1) (g := f) (y := x) (by rwa [add_comm, sup_comm])⟩,
    fun m => add_mem (Ind.mem_part.1 <| (Ind.part_pull ..).le (Ind.push_le_iff.1 le_sup_left m.1))
      (Ind.mem_part.1 <| (Ind.part_pull ..).le (Ind.push_le_iff.1 le_sup_right m.2))⟩

theorem Covers.exists_graph (h : Covers ε Y X) (x : ∀ a, (X a).IsSpace) :
    ∃ Γ : (E.sum F).Sub, (Γ ⊓ .inl ⊤).rank ≤ .ofReal ε ∧ ∀ a, (X a).inl.excess (Γ ⊔ (Y a).inr) ≤ .ofReal ε := by
  obtain ⟨t, h⟩ := h.exists
  obtain ⟨s, ⟨R, b, h⟩, fit⟩ := (h.and (eventually_all.2 fun a => eventually_fits (x a))).exists
  generalize (Subtype.val : s → _) = f at b h fit; generalize (Subtype.val : t → _) = g at b h
  have part (X : E.Sub) : X.inl.1.part (Sum.map f g) = (X.1.part f).prod (F.bot.part g) := by
    simpa [inr_bot] using part_sum (f := f) (g := g) X ⊥
  let Γ := (E.sum F).induce (.of (Sum.map f g) R.relSymm)
  have v : Γ.1.part (Sum.map f g) = R.relSymm ⊓ (E.sum F).top.part (Sum.map f g) ⊔ (E.sum F).bot.part (Sum.map f g) := by
    rw [← Ind.part_of_sup, Ind.of_inf_part, sup_comm]; rfl
  have z : (E.sum F).bot.part (Sum.map f g) = (E.bot.part f).prod (F.bot.part g) := by
    simpa [inl_bot] using part ⊥
  refine ⟨Γ, (Fits.excess (X := Γ ⊓ .inl ⊤) (f := Sum.map f g) ?_ ⊥).trans_le (ENNReal.ofReal_le_ofReal (b.trans' ?_)),
    fun a => (Fits.excess (E := E.sum F) (f := Sum.map f g) ?_ _).trans_le (ENNReal.ofReal_le_ofReal ((h a).trans' ?_))⟩
  · exact inf_le_of_left_le (sup_le_sup_left (inf_le_of_left_le (Ind.of_mono _ le_top)) _)
  · rw [Space.Sub.val_inf, Ind.part_inf, part, v, Space.Sub.val_bot, z]
    refine (excess_mono₃ (c := (R.relImage (F.bot.part g) ⊔ E.bot.part f).prod (F.bot.part g)) ?_ le_rfl).trans (by rw [excess_prod₂]; simp [exc])
    rintro _ ⟨m, k⟩
    obtain ⟨u, r, w, n, rfl⟩ := Lin.Sub.mem_sup.1 m
    replace k := (mem_prod.1 k).2; replace m := mem_prod.1 n
    exact mem_prod.2 ⟨Lin.Sub.mem_sup.2 ⟨_, mem_relImage.2 ⟨_, (add_mem_cancel_right m.2).1 k, rel_relSymm.1 (mem_iff_rel.1 r.1)⟩, _, m.1, rfl⟩, k⟩
  · refine sup_le le_sup_left (inf_le_of_left_le ((Ind.push_mono _ (fit a)).trans ?_))
    rw [Ind.push_sup, Ind.push_of]
    exact sup_le_sup le_sup_left ((Ind.of_comp (Sum.map f g) .inl ⊤).trans_le (Ind.of_mono _ le_top))
  · rw [part]
    refine (excess_mono₃ (d := ((X a).1.part f ⊓ R.relImage ((Y a).1.part g)).prod (F.bot.part g)) le_rfl (rel_le_iff.2 fun x y m => ?_)).trans
      (by rw [excess_prod₂]; simp [excess_eq_rank_sub_rank_inf₂])
    obtain ⟨⟨m, r⟩, n⟩ := rel_prod.1 m
    obtain ⟨y', n', r⟩ := mem_relImage.1 r
    have sum {X : E.Sub} {Y : F.Sub} {Z x y} (l : X.inl ⊔ Y.inr ≤ Z) (m : x ∈ X.1.part f) (n : y ∈ Y.1.part g) : (Z.1.part (Sum.map f g)).Rel x y :=
      Ind.part_mono l _ ((part_sum X Y).ge (rel_prod.2 ⟨m, n⟩))
    have k : (Γ.1.part (Sum.map f g)).Rel x y' := (sup_le_iff.1 v.ge).1 ⟨rel_relSymm.2 r, sum le_top m n'⟩
    simpa using (sum (X := ⊥) (Z := Γ ⊔ (Y a).inr) (by simp [inl_bot]) (zero_mem _) (sub_mem (Ind.part_mono (Y a).2.1 g n) n')).add
      (Ind.part_mono (le_sup_left (a := Γ.1)) _ k)

end GaussianFoundations.Lines.Isom
