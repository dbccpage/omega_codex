import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.IsomorphicFactors

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass MeasureTheory SteinbergForms.Cycle Function Factors
open RankTwoForms (ValuedField)

variable {K K₁ K' : Lin} [Tensor K] [ValuedField K] [Tensor K₁] [ValuedField K₁] [Tensor K'] [ValuedField K'] {n : ℕ} [NeZero n] {ι κ I : Type} {U V : Set Site} {x : ℝ}
  {τ : Transport K K'} {u : Transport K₁ K'} {𝒰 : Ultrafilter I}

def Transport.Keeps (τ : Transport K K') : Prop := ∀ {S} {X : K.Sub Unit}, On S (τ.emb X) ↔ On S X

theorem Iso.on {g h : IntegralOperators K} {X Y} (p : Iso g h X Y) (a : g ∈ onSites K U) (o : On U X) : On U Y := by
  rw [show Y = (IntegralOperators.val g).image X from le_antisymm (fun v m => Lin.Map.mem_image.2 ⟨_, p.2 v m⟩) (Lin.Map.image_le_iff.2 fun v m => Lin.Map.mem_preimage.2 (p.1 v m).1)]
  exact Class.HasMap.image a o

theorem Matches.insert {α β : Type} {_ : DecidableEq α} {_ : DecidableEq β} {r : α → β → Prop} {s t a b} (h : Matches r s t) (k : r a b) :
    Matches r (insert a s) (insert b t) := by simp only [Matches, Finset.mem_insert] at *; grind

theorem Matches.union {α β : Type} {_ : DecidableEq α} {_ : DecidableEq β} {r : α → β → Prop} {s t a b} (h : Matches r s t) (k : Matches r a b) :
    Matches r (s ∪ a) (t ∪ b) := by simp only [Matches, Finset.mem_union] at *; grind

theorem matches_cons {α β γ : Type} {_ : DecidableEq α} {_ : DecidableEq β} {r : α → β → Prop} {a b f g} {l : List γ} (k : r a b) (h : ∀ x ∈ l, r (f x) (g x)) :
    Matches r (a :: l.map f).toFinset (b :: l.map g).toFinset := by simp only [Matches, List.mem_toFinset, List.mem_cons, List.mem_map]; grind

theorem IsomorphicFactorData.unit {R : Factors n K Unit} (T : IsomorphicFactorData τ u R) (d) : T.g d = (T.get ()).g (curry d ()) ∧ T.h d = (T.get ()).h (curry d ()) :=
  ⟨T.mul_single () _, T.mul_single () _⟩

theorem IsomorphicFactorData.bool {R : Factors n K Bool} (T : IsomorphicFactorData τ u R) (d) :
    T.g d = (T.get false).g (curry d false) * (T.get true).g (curry d true) ∧ T.h d = (T.get true).h (curry d true) * (T.get false).h (curry d false) := by
  rw [← T.mul_single false, ← T.mul_single true, ← T.mul_single true ((T.get true).h _), ← T.mul_single false ((T.get false).h _), ← map_mul, ← map_mul]
  constructor <;> exact congrArg T.mul (funext (Bool.forall_bool.2 ⟨by rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by simp)]; simp,
    by rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by simp)]; simp⟩))

theorem IsomorphicFactorData.exists_has {R : Factors n K Unit} (T : IsomorphicFactorData τ u R) (b) {P : I → Family K Unit} {Q : I → Family K₁ Unit} (h : R.Has 𝒰 P x)
    (iso : P = ⊤ ∧ Q = ⊤ ∨ ∀ i d, Iso ((T.get ()).g (curry d ())) ((T.get ()).h (curry d ())) (τ.emb (P i d)) (u.emb (Q i d))) : ∃ x, (T.factors b).Has 𝒰 Q x := by
  have k a c := beyond_zero (R := T.factors b) (𝒰 := 𝒰) (P := Q) |>.2 (h.part.transfer (Q := Q) (g := T.g) (h := T.h) (τ := τ) (u := u) (ρ₁ := T.action b) (Scheme.isLong_total _)
    R.rat.some T.rat.some ((small_only b).1 (T.factors b).small) a c).2.defect
  obtain ⟨rfl, rfl⟩ | iso := iso
  · have e {K : Lin} [Tensor K] [ValuedField K] (R : Factors n K Unit) a x y : R.entry a a x y 1 = (R.get ()).act (curry a ()) (curry a ()) (x ()) (y ()) 1 :=
      (R.entry_pure 1).trans (R.mul_single () _)
    refine Factors.exists_has (fun _ => .top) (k (fun _ => ⟨(Action.stable_map τ).2 .top, (T.comm b).1, fun a v _ => ⟨by simp, fun x y => ?_⟩⟩)
      fun _ => ⟨(Action.stable_map u).2 .top, (T.comm b).2, fun a v _ => ⟨by simp, fun x y => ?_⟩⟩) <;> rw [(T.unit a).1, (T.unit a).2, Action.map_act]
    · rw [action_act, e, ((T.get ()).inverse ..).1]
    rw [show (T.action b).act a a x y 1 = (T.get ()).act _ _ _ _ 1 from e (T.factors b) a x y, ((T.get ()).inverse ..).2]
  have e m := ((Action.stable_map τ).2 (h.stable m).action).embeds (h := T.h) (Q := (u.emb <| Q m ·)) (T.comm b).1 fun d => by simpa only [T.unit] using iso m d
  exact Factors.exists_has (fun i _ a c z s m x y => u.emb.le_iff.1 (by
    simpa [u.val_hom] using (iso i a).image_le (iso i c) ((T.get ()).comm m x y).1 (by simpa [τ.val_hom] using τ.emb.mono (h.stable i () a c z s m x y))))
      (k (e · |>.1) fun m => ((e m).2.embeds (T.comm b).2 fun d => by simpa only [T.unit] using! And.symm (iso m d)).1)

namespace Arm
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {j : PartialFieldEmb F.const K} {j₁ : PartialFieldEmb F.const K₁}
  {M : Tuple Ω G P Unit} {g : G} {s t : Stem K Ω G P} {X Y : Factor n K} {T : Field.Twin τ u X} {T' : Field.Twin τ u Y} {v : ℝ} {A B : K.Sub Unit} {A₁ B₁ : K₁.Sub Unit}

variable (τ u) in
def Same (U : Set Site) (A : K.Sub Unit) (A₁ : K₁.Sub Unit) : Prop := τ.emb A = u.emb A₁ ∧ On Uᶜ (τ.emb A)

theorem Same.inf (a : Same τ u U A A₁) (b : Same τ u U B B₁) : Same τ u U (A ⊓ B) (A₁ ⊓ B₁) := ⟨by simp [a.1, b.1], τ.emb.map_inf A B ▸ Class.inf _ a.2 b.2⟩

theorem Same.iso (a : Same τ u U A A₁) {g h : onSites K' U} (p : Iso g h (τ.emb B) (u.emb B₁)) : Iso g h (τ.emb (B ⊓ A)) (u.emb (B₁ ⊓ A₁)) := by
  simpa only [Hom.map_inf, a.1] using p.inf_off g.2 h.2 a.2

variable (s T j j₁ v) in
structure Copy where
  (source rel : (Fin 2 → ℕ) → K₁.Sub Unit)
  iso (a) : Iso (T.g a) (T.h a) (τ.emb (s.source a)) (u.emb (source a)) ∧ Iso (T.g a) (T.h a) (τ.emb (s.rel a)) (u.emb (rel a))
  fits : s.Fits j X v
  le : X.sites ⊆ T.sites
  off : Disjoint T.sites s.sites
  keeps : τ.Keeps ∧ u.Keeps
  ground {A : Ω.Sub Unit} : F.const A → τ.emb (j A) = u.emb (j₁ A)

namespace Copy
variable (c : Copy j j₁ s T v) (c' : Copy j j₁ t T' v)

abbrev stem : Stem K₁ Ω G P := ⟨s.stop, s.path, c.source, c.rel⟩

include c in
theorem same {A} (m : F.const A) (o : On V A) (d : Disjoint U V) : Same τ u U (j A) (j₁ A) := ⟨c.ground m, c.keeps.1.2 (j.on m (On.compl o d))⟩

theorem fits' (b) : c.stem.Fits j₁ (T.factor b) v :=
  ⟨c.fits.path.off c.off, c.fits.long, c.fits.nonempty.mono c.le, fun a => c.keeps.2.1 ((c.iso a).1.on (T.g a).2 (c.keeps.1.2 (On.mono (c.fits.source a) c.le))),
    fun a => c.keeps.2.1 ((c.iso a).2.on (On.inl (T.g a).2) (c.keeps.1.2 (On.mono (c.fits.rel a) (Set.union_subset_union_left _ c.le)))), fun a => u.emb.le_iff.1 fun x m =>
      have k := (c.iso a).2.2 x m
      k.2 ▸ (((c.same (s.stop.const_space c.fits.path.1.mem) s.stop.on_space (c.off.mono_right le_sup_left)).iso (c.iso a).1).1 _ (τ.emb.mono (c.fits.le a) k.1)).1⟩

include c in
theorem same_of_mem_pathDiagonals (m : Cyc.Wide F (M.frame ()) 1 (U ∪ s.sites)) (d : Disjoint U s.sites) (g) : ∀ A ∈ s.pathDiagonals M g, Same τ u U (j A) (j₁ A) := fun A a =>
  c.same (s.const_starRelations M g (c.fits.path.off (sites_unit M ▸ m.off.symm.mono_right le_sup_right)) (fun _ => m.mem) (fun _ => m.le) A a)
    ((s.take_eq_edges_and_drop_on_sites M g (k := 0) (by simp)).2 A a) (d.union_right (sites_unit M ▸ m.off.mono_left le_sup_left))

variable [Countable I] (𝒰)
include 𝒰

theorem short {k} (l : k ≤ n) (i d) : Iso (T.g (curry d ())) (T.h (curry d ())) (τ.emb (s.short I j () k i d)) (u.emb (c.stem.short I j₁ () k i d)) := by
  have e := List.take_append_drop (k + 1) (s.stop :: s.path)
  have q := (isPath_append.1 (e.symm ▸ c.fits.path.off c.off)).1
  have top a := (c.same (const_spaces q) (on_spaces _) q.disjoint).iso (c.iso a).1
  obtain ⟨M, m, z, off⟩ := F.exists_tuple (ι := Unit) (T.countable.union (countable_sitesOf (s.stop :: s.path))) (w := 1) fun _ _ => one_pos
  refine (Matches.spec (τ := τ) (u := u) 𝒰 (g := fun d => T.g (curry d ())) (h := fun d => T.h (curry d ())) (W := ((s.put I ()).take k).top (steady j))
    (W₁ := ((c.stem.put I ()).take k).top (steady j₁)) (s := ((s.put I ()).take k).inner (steady j)) (t := ((c.stem.put I ()).take k).inner (steady j₁))
      (matches_cons (fun i d => ?_) fun A a i d => ?_)).1 i d
  · rw [Pi.inf_apply, Pi.inf_apply, Pi.inf_apply, Pi.inf_apply, Hom.map_inf, Hom.map_inf]; exact (top _).inf (c.iso _).2
  exact (c.same_of_mem_pathDiagonals (M := M) ⟨m (), by simp [z], sites_unit M ▸ off⟩ c.off 1 A
    (List.mem_of_mem_take ((s.take_eq_edges_and_drop_on_sites M 1 (l.trans ((le_max_left ..).trans c.fits.long.le))).1 ▸ a))).iso (top _)

theorem one (m : Cyc.Wide F (M.frame ()) 1 (T.sites ∪ s.sites)) (k : κ) {E ξ : I → _} {E₁ ξ₁ : I → _} (e : ∀ i, Same τ u T.sites (E i) (E₁ i))
    (x : ∀ i, Same τ u T.sites (ξ i) (ξ₁ i)) :
    letI r (A : I → Family K κ) (B : I → Family K₁ κ) := ∀ i d, Iso (T.g (curry d k)) (T.h (curry d k)) (τ.emb (A i d)) (u.emb (B i d))
    r ((s.put I k).top (steady j) ⊓ (steady j M.space ⊓ fun i _ => E i)) ((c.stem.put I k).top (steady j₁) ⊓ (steady j₁ M.space ⊓ fun i _ => E₁ i)) ∧
    r ((s.put I k).ends M (steady j) (fun i _ => E i) fun i _ => ξ i) ((c.stem.put I k).ends M (steady j₁) (fun i _ => E₁ i) fun i _ => ξ₁ i) ∧
    (((s.put I k).map (limit 𝒰)).Flat M (fun X => limit 𝒰 (steady j X)) (fun _ => ulim 𝒰 E) (fun _ => ulim 𝒰 ξ) →
      ((c.stem.put I k).map (limit 𝒰)).Flat M (fun X => limit 𝒰 (steady j₁ X)) (fun _ => ulim 𝒰 E₁) fun _ => ulim 𝒰 ξ₁) := by
  classical
  have top i a := ((c.same (M.const_space fun _ => m.mem) M.on_space (sites_unit M ▸ m.off.mono_left le_sup_left)).inf (e i)).iso
    ((c.same (const_spaces c.fits.path) (on_spaces _) c.off).iso (c.iso a).1)
  rw [Flat, Flat, marks_map _ M 1 (steady j) _ fun _ _ => rfl, marks_map _ M 1 (steady j₁) _ fun _ _ => rfl]
  unfold ends
  refine ⟨fun i d => top i _, (Matches.spec (τ := τ) (u := u) 𝒰 (g := fun d => T.g (curry d k)) (h := fun d => T.h (curry d k))
    (s := insert (fun i _ => ξ i) ((s.put I k).marks M 1 (steady j))) (t := insert (fun i _ => ξ₁ i) ((c.stem.put I k).marks M 1 (steady j₁))) (Matches.insert (matches_cons (fun i d => ?_)
    fun A a i d => ?_) fun i d => ?_)).imp_right fun h => ?_⟩
  · rw [Pi.inf_apply, Pi.inf_apply, Hom.map_inf, Pi.inf_apply _ (c.stem.put I k).rel, Pi.inf_apply _ ((c.stem.put I k).rel i), u.emb.map_inf]
    exact (top i _).inf (c.iso _).2
  · exact (c.same_of_mem_pathDiagonals m c.off 1 A a).iso (top i _)
  · exact (x i).iso (top i _)
  simp only [Arm.top, InfHomClass.map_inf, coe_insert, coe_image, Set.image_insert_eq] at h ⊢; exact h

theorem two (m : Cyc.Wide F (M.frame ()) 1 (T.sites ∪ T'.sites ∪ (s.sites ∪ t.sites))) (apart : Disjoint (T.sites ∪ s.sites) (T'.sites ∪ t.sites)) (k l : κ) (g) :
    letI r (A : I → Family K κ) (B : I → Family K₁ κ) := ∀ i d,
      Iso ((T'.g (curry d l)).1 * (T.g (curry d k)).1) ((T.h (curry d k)).1 * (T'.h (curry d l)).1) (τ.emb (A i d)) (u.emb (B i d))
    r ((s.put I k).whole (t.put I l) M (steady j)) ((c.stem.put I k).whole (c'.stem.put I l) M (steady j₁)) ∧
    r ((s.put I k).null (t.put I l) M g (steady j)) ((c.stem.put I k).null (c'.stem.put I l) M g (steady j₁)) ∧
    (((s.put I k).map (limit 𝒰)).Flat₂ ((t.put I l).map (limit 𝒰)) M g (fun X => limit 𝒰 (steady j X)) →
      ((c.stem.put I k).map (limit 𝒰)).Flat₂ ((c'.stem.put I l).map (limit 𝒰)) M g fun X => limit 𝒰 (steady j₁ X)) := by
  classical
  let G (d : κ × Fin 2 → ℕ) : onSites K' (T.sites ∪ T'.sites) := ⟨_, On.inr (T'.g (curry d l)).2⟩ * ⟨_, On.inl (T.g (curry d k)).2⟩
  let H (d : κ × Fin 2 → ℕ) : onSites K' (T.sites ∪ T'.sites) := ⟨_, On.inl (T.h (curry d k)).2⟩ * ⟨_, On.inr (T'.h (curry d l)).2⟩
  have mul {A A₁ B B₁} d (a : Iso (T.g (curry d k)) (T.h (curry d k)) (τ.emb A) (u.emb A₁)) (b : Iso (T'.g (curry d l)) (T'.h (curry d l)) (τ.emb B) (u.emb B₁))
      (o : On (X.sites ∪ s.stop.sites) A) (p : On (Y.sites ∪ t.stop.sites) B) : Iso (G d) (H d) (τ.emb (A ⊓ B)) (u.emb (A₁ ⊓ B₁)) := by
    rw [Hom.map_inf, Hom.map_inf, inf_comm (u.emb A₁)]
    refine (a.inf_off (T.g _).2 (T.h _).2 (c.keeps.1.2 (On.compl p (apart.mono le_sup_left (Set.union_subset_union c'.le le_sup_left))))).trans ?_
    exact inf_comm (τ.emb B) _ ▸ b.inf_off (T'.g _).2 (T'.h _).2 (On.compl (a.on (U := T.sites ∪ s.sites) (On.inl (T.g _).2)
      (c.keeps.1.2 (On.mono o (Set.union_subset_union c.le le_sup_left)))) (apart.symm.mono_left le_sup_left))
  have d₁ := c.off.union_left (apart.symm.mono le_sup_left le_sup_right)
  have d₂ := (apart.mono le_sup_left le_sup_right).union_left c'.off
  have top i d : Iso (G d) (H d) (τ.emb ((s.put I k).whole (t.put I l) M (steady j) i d)) (u.emb ((c.stem.put I k).whole (c'.stem.put I l) M (steady j₁) i d)) := by
    convert (((c.same (const_spaces c.fits.path) (on_spaces _) d₁).inf (c.same (const_spaces c'.fits.path) (on_spaces _) d₂)).inf
      (c.same (M.const_space fun _ => m.mem) M.on_space (sites_unit M ▸ m.off.mono_left le_sup_left))).iso
        (mul d (c.iso _).1 (c'.iso _).1 (On.inl (c.fits.source _)) (On.inl (c'.fits.source _))) using 2 <;> simp only [whole, Arm.top, Pi.inf_apply, steady, Arm.map] <;> ac_rfl
  rw [Flat₂, Flat₂, both, both, marks_map _ M 1 (steady j) _ fun _ _ => rfl, marks_map _ M 1 (steady j₁) _ fun _ _ => rfl, marks_map _ M g (steady j) _ fun _ _ => rfl,
    marks_map _ M g (steady j₁) _ fun _ _ => rfl]
  have left {α : Type} [Lattice α] (a b c d e : α) : a ⊓ (b ⊓ c) ⊓ (d ⊓ b) = a ⊓ (b ⊓ c) ⊓ d ∧ a ⊓ b ⊓ c ⊓ e ⊓ (a ⊓ d) = a ⊓ b ⊓ c ⊓ e ⊓ d := ⟨by ac_rfl, by ac_rfl⟩
  refine ⟨top, (Matches.spec (τ := τ) (u := u) 𝒰 (g := (G ·)) (h := (H ·)) (s := (s.put I k).both (t.put I l) M g (steady j))
    (t := (c.stem.put I k).both (c'.stem.put I l) M g (steady j₁)) (Matches.union (matches_cons (fun i d => ?_) fun A a i d => ?_)
    (matches_cons (fun i d => ?_) fun A a i d => ?_))).imp_right fun h => ?_⟩
  · have := (top i d).inf (mul d (c.iso _).2 (c'.iso _).1 (c.fits.rel _) (On.inl (c'.fits.source _)))
    rw [← Hom.map_inf, ← Hom.map_inf] at this
    convert this using 2 <;> exact (left _ _ _ _ ⊤).1.symm
  · exact (c.same_of_mem_pathDiagonals ⟨m.1, m.2, m.3.mono_left (Set.union_subset_union_right _ le_sup_left)⟩ d₁ 1 A a).iso (top i d)
  · have := (top i d).inf (mul d (c.iso _).1 (c'.iso _).2 (On.inl (c.fits.source _)) (c'.fits.rel _))
    rw [← Hom.map_inf, ← Hom.map_inf] at this
    convert this using 2 <;> exact (left ..).2.symm
  · exact (c'.same_of_mem_pathDiagonals ⟨m.1, m.2, m.3.mono_left (Set.union_subset_union_right _ le_sup_right)⟩ d₂ g A a).iso (top i d)
  simp only [whole, both, Arm.top, InfHomClass.map_inf, coe_union, coe_image, Set.image_union] at h ⊢; exact h

end Copy
end Arm

theorem Factors.Num.unique [Fintype ι] [DecidableEq ι] {R : Factors n K ι} {S : ι → R.nets.Parts} {ν W} {Φ : Nets.Functional S ν W} {Z Q x y} :
    R.Num Φ (𝒰 : Filter I) Z Q x → R.Num Φ 𝒰 Z Q y → x = y := fun ⟨_, _, a, b, e⟩ ⟨_, _, c, d, k⟩ => by
  rw [e, k, tendsto_nhds_unique a.2.number c.2.number, tendsto_nhds_unique b.2.number d.2.number]

open Descent
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E N N' : Lin} [Tensor E] [Complete E] [IsRich E] {𝔰 : Scope C E}
  {𝓜 : SteinbergForms.Model 𝔰} [𝓜.S.Smooth] {e : 𝔾c → ℝ} {B : Basis 𝓜 e} [Tensor N] [Complete N] [IsRich N] [Tensor N'] [Complete N'] [IsRich N'] {i : SitedFieldEmbedding B.K N}

theorem agrees_uprod (f : SitedFieldEmbedding N N') :
    Cyc.Agrees ((udiag B.𝒰 N).compPartialFieldEmb (ground B i)) (.uprod B.𝒰 fun _ => f) ((udiag B.𝒰 N').compPartialFieldEmb (ground B (f.comp i))) := fun _ _ _ _ => by simp

theorem Terms.isValid (y : Terms B i V) : y.Valid V := (y.valid 0).at' (X := y.rel) (y.ultralimitTermEq ▸ on_ultralimit (.of_forall (y.valid · |>.on)))

def Terms.map (y : Terms B i V) (f : SitedFieldEmbedding N N') : Terms B (f.comp i) V :=
  ⟨y.toCyc.map (.uprod B.𝒰 fun _ => f), (f <| y.term ·), _, y.isBundle.map (agrees_uprod f), by simp [← y.ultralimitTermEq], fun m => (y.valid m).map f⟩

set_option maxHeartbeats 1600000 in
theorem Grid.packed {f : SitedFieldEmbedding N K} {d : SitedFieldEmbedding N K₁} (Γ : Grid B (d.comp i)) (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g)
    (same : ∀ X : N.Sub Unit, τ.emb (f X) = u.emb (d X)) {R : Factors n K Bool} (T : IsomorphicFactorData τ u R) {s : Bool → ArmOnVariety 𝓜.S ((Fin 2 → ℕ) → K.Sub Unit)} {v}
    (c : ∀ k, (s k).Copy (ground B (f.comp i)) (ground B (d.comp i)) (T.get k) v)
    (has : ∀ k, ∀ X ∈ (s k).regularityTestFamilies n ℕ (ground B (f.comp i)), ∃ x, (R.one k).Has B.𝒰 X x)
    (twig : ∀ {κ} k (l : κ), ((s k).put ℕ l).IsTwig (ground B (f.comp i)) (T.get k).sites v) (count : V.Countable) (off : ∀ k, Disjoint ((T.get k).sites ∪ (s k).sites) V)
    (apart : Disjoint ((T.get true).sites ∪ (s true).sites) ((T.get false).sites ∪ (s false).sites)) {y : Fin B.r → Terms B i V}
    (basis : ∀ k, (y k).toCyc = (B.y k).map (.uprod B.𝒰 fun _ => i)) : ∃ z : Bool → Fin B.r → ℝ,
      (∀ k (y' : Terms B i V), (s k).One B.𝒰 (ground B (f.comp i)) e (threshold 𝓜.S v (s k).path.length y'.size) (R.one k)
        (Scheme.number (R.one k).cuts) y'.toCyc (f <| y'.term ·)
        (∑ a, ∑ b, z k a * B.matrix⁻¹ a b * Cyc.pair ((udiag B.𝒰 N).compPartialFieldEmb (ground B i)) e y'.toCyc (y b).toCyc)) ∧
      Arm.Two B.𝒰 (ground B (f.comp i)) (s true) (s false) e (threshold₂ 𝓜.S v (s true).path.length (s false).path.length)
        R (Scheme.number R.cuts) (∑ a, ∑ b, z true a * B.matrix⁻¹ a b * z false b) := by
  have ev k {big} := eventually_wide (big := big) (F := 𝓜.v.toGround) 1 ((T.get k).countable.union (countable_sitesOf ((s k).stop :: (s k).path)))
  have plain k {X W} (o : On W X) (h : Disjoint (T.get k).sites W) : Arm.Same τ u (T.get k).sites (f X) (d X) := ⟨same X, (c k).keeps.1.2 (f.on (On.compl o h))⟩
  have flat {κ} k (l : κ) : ((c k).stem.put ℕ l).IsFlat B.𝒰 (ground B (d.comp i)) := by
    filter_upwards [ev k, (twig k l).eventually_flat B.𝒰] with M m h
    simpa only [ultralimit_top₂, ultralimit_bot] using! ((c k).one B.𝒰 m l (E := fun _ => ⊤) (E₁ := fun _ => ⊤) (ξ := fun _ => ⊥) (ξ₁ := fun _ => ⊥) (by simp [Arm.Same])
      (by simp [Arm.Same])).2.2 (by simpa only [ultralimit_top₂, ultralimit_bot] using! h)
  have ends k (y : Terms B i V) {big} : ∀ᶠ M in wide 𝓜.v.toGround (max big ‖y.frame.width‖),
      Arm.Same τ u (T.get k).sites (ground B (f.comp i) y.frame.space) (ground B (d.comp i) y.frame.space) ∧ ∀ g m,
      Arm.Same τ u (T.get k).sites (((y.at' (f (y.term m))).term (ground B (f.comp i))).null (ground B (f.comp i)) ((M.frame ()).translate g))
        (((y.at' (d (y.term m))).term (ground B (d.comp i))).null (ground B (d.comp i)) ((M.frame ()).translate g)) := by
    filter_upwards [ev k, eventually_root y.toCyc (y.valid 0).fits count] with M m root
    refine ⟨plain k (Cyc.on_space (j := ground B i) y.mem) ((off k).mono le_sup_left (y.valid 0).sites), fun g l => ?_⟩
    simpa only [Cyc.Term.null, Cyc.Term.top, Cyc.term, Cyc.at', Hom.map_inf, Hom.map_sup, top_inf_eq] using! plain k
      (((y.valid l).term (j := ground B i)).on_null (root.translate g)) (((off k).union_right m.off).mono_left le_sup_left)
  have null {N : Lin} [Tensor N] [Complete N] {i : SitedFieldEmbedding B.K N} (y : Terms B i V) M : (y.toCyc.term ((udiag B.𝒰 N).compPartialFieldEmb (ground B i))).null
      ((udiag B.𝒰 N).compPartialFieldEmb (ground B i)) M = ulim B.𝒰 fun m => ((y.at' (y.term m)).term (ground B i)).null (ground B i) M := by
    simp only [Cyc.Term.null, Cyc.Term.top, Cyc.term, Cyc.at', ultralimit_inf, ultralimit_sup, top_inf_eq, y.ultralimitTermEq]; rfl
  have flat₁ {κ} k (l : κ) (y : Terms B i V) : (y.map d).IsFlat ((c k).stem.put ℕ l) v := by
    have h := (twig k l).eventually_flat_bundle (y := (y.map f).toCyc) (v' := y.size) B.𝒰 (y.map f).isBundle (y.map f).isValid count (off k)
    unfold Arm.IsFlatOn at h; unfold Terms.IsFlat Arm.IsFlatOn
    rw [show (y.map f).frame.width = y.frame.width from rfl] at h; rw [show (y.map d).frame.width = y.frame.width from rfl]
    filter_upwards [ev k, ends k y, h] with M m e h g
    specialize h g
    rw [null] at h ⊢
    exact ((c k).one B.𝒰 m l (fun _ => e.1) (e.2 g⁻¹)).2.2 h
  have ev₂ {big} := eventually_wide (big := big) (F := 𝓜.v.toGround) 1 (((T.get true).countable.union (T.get false).countable).union
    ((countable_sitesOf ((s true).stop :: (s true).path)).union (countable_sitesOf ((s false).stop :: (s false).path))))
  have ex b := Γ.total int symm (T.factors b) (c · |>.stem) (fun k => (c k).fits' _) (fun k => by
    rintro _ ((rfl | rfl) | ⟨l, le, rfl⟩)
    · exact (has k _ (.inl (.inl rfl))).elim fun _ h => (T.one k).exists_has (fun _ => b k) h (.inl ⟨rfl, rfl⟩)
    · exact (has k _ (.inl (.inr rfl))).elim fun _ h => (T.one k).exists_has (fun _ => b k) h (.inr fun _ _ => ((c k).iso _).1)
    exact (has k _ (.inr ⟨l, le, rfl⟩)).elim fun _ h => (T.one k).exists_has (fun _ => b k) h (.inr ((c k).short B.𝒰 le))) count off apart (y := (y · |>.map d))
    (fun k => by
      obtain ⟨X, _, x⟩ := exists_ultralimit_eq (B.y k).rel
      simp [Terms.map, basis, Cyc.map, ← x]) flat (fun y : Terms B i V => y.map d) (fun k l => Sum.forall.2 ⟨fun _ => flat₁ k l _, flat₁ k l⟩) fun k l big => by
      filter_upwards [ev₂, (twig true k).eventually_flat₂ B.𝒰 (twig false l) apart big] with M m h g using ((c true).two B.𝒰 (c false) m apart k l g).2.2 (h g)
  have back k b (y : Terms B i V) {x big} (h : (c k).stem.One B.𝒰 (ground B (d.comp i)) e big ((T.one k).factors fun _ => b) (Scheme.total fun _ => (R.cuts k).only b) y.toCyc
      (d <| y.term ·) x) : (s k).One B.𝒰 (ground B (f.comp i)) e big (R.one k) (Scheme.total fun _ => (R.cuts k).only b) y.toCyc (f <| y.term ·) x := h.mono <| by
    filter_upwards [ev k, ends k y] with M m e g x ⟨_, _, p, q, z⟩
    obtain ⟨top, rel, -⟩ := (c k).one B.𝒰 m () (fun _ => e.1) (e.2 g⁻¹)
    exact ⟨_, _, (T.one k).hasPart (fun _ => b) (by simpa only [IsomorphicFactorData.unit] using! top) p, (T.one k).hasPart (fun _ => b) (by simpa only [IsomorphicFactorData.unit] using! rel) q, z⟩
  choose z first one two using ex
  obtain ⟨Z, eq⟩ : ∃ Z : Bool → Bool → Fin B.r → ℝ, ∀ b k a, z b k a = Z k (b k) a := ⟨fun k b => z (fun _ => b) k, fun b k a =>
    (back k (b k) (y a) (first b k a)).unique (back k (b k) (y a) (first (fun _ => b k) k a)) fun M _ _ _ p q =>
      mul_left_cancel₀ (y a).frame.unit_pos.ne' (mul_left_cancel₀ M.unit_pos.ne' (p.unique q))⟩
  have pair (y y' : Terms B i V) : Cyc.pair ((udiag B.𝒰 K₁).compPartialFieldEmb (ground B (d.comp i))) e (y.map d).toCyc (y'.map d).toCyc =
      Cyc.pair ((udiag B.𝒰 N).compPartialFieldEmb (ground B i)) e y.toCyc y'.toCyc :=
    (y.isBundle.mono (le_max_left _ y'.size)).pair_map (y'.isBundle.mono (le_max_right ..)) (agrees_uprod d)
  refine ⟨fun k a => Z k true a - Z k false a, fun k y' => ?_, ?_⟩
  · refine (congrArg _ ?_).mp (Extrapolates.sum (fun b : Unit → Bool => back k (b ()) y' (one (fun _ => b ()) k y')) (fun b => ∏ c, if b c then 1 else -1)
      (.of_forall fun M g x h => (congrArg _ ?_).mp (num_number (R := R.one k) h)))
    · rw [← (Equiv.funUnique Unit Bool).symm.sum_comp]; simp [eq, pair, sub_mul, ← sub_eq_add_neg]
    simp only [Finset.mul_sum, mul_left_comm]
  refine (congrArg _ ?_).mp (Extrapolates.sum two (fun b => ∏ c, if b c then 1 else -1) (ev₂.mono fun M m g x h =>
    (congrArg _ ?_).mp (num_number (R := R) (x := (M.unit * x ·)) fun b => ?_)))
  · rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp]; simp [Fintype.sum_prod_type, eq, sub_mul, mul_sub]; ring
  · simp only [Finset.mul_sum, mul_left_comm]
  obtain ⟨_, _, p, q, z⟩ := h b
  obtain ⟨top, rel, -⟩ := (c true).two B.𝒰 (c false) m apart true false g
  exact ⟨_, _, T.hasPart b (by simpa only [IsomorphicFactorData.bool] using! top) p, T.hasPart b (by simpa only [IsomorphicFactorData.bool] using! rel) q, z⟩

end SteinbergForms.Lifting.Field
