import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.RowsAsRays

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory RamanujanBound Grand.Limit Products.Lat Products.Lat.Stage Topology Products.Union
open Filter hiding principal map comap
open HeartRankSequence.Space (Wide IsMap push pull)
open Order.Ideal (principal principal_le_iff)
variable {P ι γ : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {x : F.Axis} {g g' e : Point} {u : ℚ≥0} {β : ℝ}
  {p : RowRelationData W x} {I J : W.Part} {N A : W.Sub}

namespace Scene
variable (S : Scene p u β)

structure Over (Q : S.rowRankSequence.Space) (a : p.Place g) where
  π (n : ι) : (W.M n).obj (a.a n) →ₗ[(W.Y n).Cᵐᵒᵖ] Q.V n
  onto (n : ι) : (π n).range = ⊤
  ker (n : ι) : (π n).ker = (S.Z n).1 (a.a n)

abbrev first (a : p.Place g) : S.Over (S.space a) a := ⟨fun _ => Submodule.mkQ _, fun _ => Submodule.range_mkQ _, fun _ => Submodule.ker_mkQ _⟩
abbrev rowQuotientMap (a : p.Place g) (t) : S.Over ((S.ray a).row t) (a.add (x.i.by t)) := ⟨fun _ => Submodule.mkQ _, fun _ => Submodule.range_mkQ _, fun _ => Submodule.ker_mkQ _⟩

namespace Over
variable {S} {Q Q' : S.rowRankSequence.Space} {a : p.Place g} {b : p.Place g'} (o : S.Over Q a) (o' : S.Over Q' b)

def sub (N : W.Sub) : Q.Sub := fun n => ((N n).1 (a.a n)).map (o.π n)
theorem sub_sup (N A) : o.sub (N ⊔ A) = o.sub N ⊔ o.sub A := funext fun _ => Submodule.map_sup ..
theorem sub_mono : Monotone o.sub := .of_map_sup o.sub_sup
theorem sub_top : o.sub ⊤ = ⊤ := funext fun n => (Submodule.map_top _).trans (o.onto n)
theorem sub_eq_bot (h : N ≤ S.Z) : o.sub N = ⊥ := funext fun n => LinearMap.le_ker_iff_map.1 ((h n _).trans (o.ker n).ge)
def part : W.Part → Q.Part := image o.sub_mono

theorem gc : GaloisConnection o.part fun J => ⟨⟨o.sub ⁻¹' J, fun _ _ l => J.lower (o.sub_mono l)⟩, ⟨⊥, show o.sub ⊥ ∈ J from (o.sub_eq_bot bot_le).symm ▸ J.bot_mem (P := Q.Sub)⟩,
  fun N a A b => ⟨N ⊔ A, show o.sub _ ∈ J from (o.sub_sup N A).symm ▸ J.sup_mem (P := Q.Sub) a b, le_sup_left, le_sup_right⟩⟩ := fun _ _ => image_le _
theorem mono : Monotone o.part := o.gc.monotone_l
theorem part_top : o.part ⊤ = ⊤ := top_unique fun _ _ => ⟨⊤, trivial, le_top.trans o.sub_top.ge⟩

theorem tendsto (N A) : Tendsto (term a.a N (A ⊔ p.rel)) F.𝒰 (𝓝 (ex (o.sub N) (o.sub A))) := by
  have : Tendsto (term a.a N (A ⊔ S.Z)) F.𝒰 _ := (HeartRankSequence.Space.tendsto_ex (o.sub N) (o.sub A)).congr fun n => by
    rw [HeartRankSequence.Space.term, div_div_div_cancel_right₀ (S.pos n).ne', term_eq]
    exact congr($((relLength_map_left ..).trans (congrArg _ ((Submodule.comap_map_eq ..).trans (congrArg _ (o.ker n))))) / _)
  refine this.squeeze (by simpa using this.add (S.near a)) (term_mono le_rfl (sup_le_sup_left S.le _) _) fun n => ?_
  simp only [term_eq, ← add_div]
  refine div_le_div_of_nonneg_right ((relLength_triangle₂ _ (((A ⊔ S.Z) n).1 _) _).trans (add_le_add le_rfl ((relLength_sup_le₂ ..).trans ?_))) (W.pos n).le
  exact (add_le_add (relLength_eq_zero_of_le le_sup_left).le (relLength_mono₂ le_rfl le_sup_right)).trans (zero_add _).le

theorem ex_part (h : I.IsTame g) (k : J.IsTame g) (m : p.rel ∈ J) : ex (o.part I) (o.part J) = exc g I J :=
  tendsto_nhds_unique_of_frequently_eq (Spans.large_ex ((tendsto_image _ I).comp tendsto_fst) ((tendsto_image _ J).comp tendsto_snd)) (tendsto_excess_large tendsto_fst tendsto_snd g) <|
    (frequently_prod_and.2 ⟨h, k.and_eventually (eventually_ge m)⟩).mono fun N ⟨h, k, l⟩ =>
      tendsto_nhds_unique (o.tendsto N.1 N.2) ((sup_of_le_left l).symm ▸ h.tendsto k a.pos a.near)

variable {φ : ∀ n, Q.V n ⟶ Q'.V n} (v : W.Endo e) (h : ∀ n, a.a n + v.shift n = b.a n) (comm : ∀ n, (φ n).hom ∘ₗ o.π n = o'.π n ∘ₗ (v.u n).app _ _)
include h comm

theorem push_sub (N) : push φ (o.sub N) = o'.sub (v.push N) := funext fun n =>
  (Submodule.map_comp ..).symm.trans (congr(Submodule.map $(comm n) _).trans ((Submodule.map_comp ..).trans (congrArg _ ((v.u n).map_apply (h n) _).symm)))

theorem map_part (I) : HeartRankSequence.Space.map φ (o.part I) = o'.part (v.map I) := by
  simp only [part, Endo.map, image_image]; congr 1; exact funext (o.push_sub o' v h comm)

end Over

variable (a : p.Place g) (b : p.Place g')

theorem span_part (t I) : (S.ray a).span t ((S.first a).part I) = (S.rowQuotientMap a t).part (Stage.span (x.i.by t) I) :=
  (iSup_congr fun z : W.Scalar _ => (S.first a).map_part (S.rowQuotientMap a t) z.endo (fun _ => rfl) (fun _ => rfl) I).trans (S.rowQuotientMap a t).gc.l_iSup.symm

def hom (v : W.Endo e) (op : ∀ n, p.Op n (v.u n)) (h : ∀ n, a.a n + v.shift n = b.a n) : (S.ray a).Hom (S.ray b) where
  φ n := ModuleCat.ofHom (Submodule.mapQ _ _ _ ((S.view n).keeps (op n) (h n)))
  isMap n := (S.view n).lift (a := a.row n) (b := b.row n) (op n) (h n)
  row t n := ModuleCat.ofHom (Submodule.mapQ _ _ _ ((S.view n).keeps (op n) (a := a.a n + F.deg (x.i.by t) n) (b := b.a n + F.deg (x.i.by t) n) (by rw [add_right_comm, h])))
  comm t z n := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun w => congrArg ((S.Z n).1 _).mkQ
    ((v.u n).comm (b := a.a n + F.deg (x.i.by t) n) (b' := b.a n + F.deg (x.i.by t) n) (h n) (by rw [add_right_comm, h]) _ w).symm

theorem exists_step (b : p.Place g) (c : ∀ n, IsConvex (b.a n - a.a n).1) : ∃ f : (S.ray a).Hom (S.ray b), pull f.φ ⊥ ≲ ⊥ ∧ (∀ t, pull (f.row t) ⊥ ≲ ⊥) ∧ ⊤ ≲ push f.φ ⊤ ∧
    ∀ ⦃I : W.Part⦄, I.IsTame g → HeartRankSequence.Space.map f.φ ((S.first a).part I) ≤ (S.first b).part I ∧ (S.first b).part I ≲ HeartRankSequence.Space.map f.φ ((S.first a).part I) := by
  have tiny : F.Tiny (b.a - a.a) := (b.near.add a.near.neg).congr
  obtain ⟨z, inv⟩ := W.exists_central (δ := b.a - a.a) c
  let v : W.Endo 0 := ⟨_, tiny.congr, z.u⟩
  have key {g Q Q'} {a' b' : p.Place g} (o : S.Over Q a') (o' : S.Over Q' b') {φ} (h) (comm) := And.intro (o.push_sub (φ := φ) o' v h comm) <|
    show ∀ {N : W.Sub}, N.IsTame g → o'.sub N ≲ o'.sub (v.push N) from fun k =>
      le_of_tendsto_of_tendsto' (o'.tendsto ..) (k.onto z tiny c inv a'.pos a'.near) fun n => by
        rw [show a'.a + (b.a - a.a) = b'.a from funext h, iSup_const]; exact term_mono le_rfl le_sup_left ..
  have both {g Q Q'} {a' b' : p.Place g} (o : S.Over Q a') (o' : S.Over Q' b') {φ} (h) (comm : ∀ n, (φ n : Q.V n ⟶ Q'.V n).hom ∘ₗ o.π n = o'.π n ∘ₗ (v.u n).app _ _) :=
    have onto : ⊤ ≲ push φ ⊤ := by simpa only [← (key o o' h comm).1, Over.sub_top] using (key o o' h comm).2 (.top a'.pos)
    And.intro onto <| show pull φ ⊥ ≲ ⊥ by
      have size {Q} {a : p.Place g} (o : S.Over Q a) := tendsto_nhds_unique (o.tendsto ⊤ ⊥) ((bot_sup_eq p.rel).symm ▸ (Sub.IsTame.top a.pos).tendsto (p.tame a.has) a.pos a.near)
      have := (size o).trans (size o').symm
      simp only [Over.sub_top, Over.sub_eq_bot _ bot_le] at this
      replace := this.trans_le (onto.ex_le .rfl)
      rw [HeartRankSequence.Space.ex_push, ex_of_le le_top, ex_of_le le_top] at this; rw [Within, ex_of_le bot_le]; linarith
  have h (n) : a.a n + v.shift n = b.a n := add_sub_cancel ..
  let f := S.hom a b v (fun n => p.central ..) h
  obtain ⟨onto, inj⟩ := both (S.first a) (S.first b) (φ := f.φ) h fun _ => rfl
  refine ⟨f, inj, fun t => (both (S.rowQuotientMap a t) (S.rowQuotientMap b t) (φ := f.row t) (fun n => (add_right_comm ..).trans congr($(h n) + _)) fun _ => rfl).2, onto, fun I k => ?_⟩
  rw [(S.first a).map_part (S.first b) v h fun _ => rfl]
  refine ⟨(S.first b).mono ((image_le _).2 fun N => I.lower fun n _ _ ⟨_, m, e⟩ => e ▸ GradedSubmodules.act_mem (N n) m _ _),
    .of_frequently ((tendsto_image _ I).frequently ((k.and_eventually (eventually_mem I)).mono fun N k => ?_))⟩
  exact (within_principal.2 ((key (S.first a) (S.first b) (φ := f.φ) h fun _ => rfl).2 k.1)).mono le_rfl (principal_le_iff.2 (mem_image _ (mem_image _ k.2)))

theorem exists_above (has : ∀ i, p.low i < g i) {κ : Type} [Fintype κ] {s : κ → ι → Deg H} (h : ∀ k, F.Near g (s k)) : ∃ a : p.Place g, ∀ k n, IsConvex (a.a n - s k n).1 := by
  suffices ∀ t : Finset κ, ∃ a : p.Place g, ∀ k ∈ t, ∀ n, IsConvex (a.a n - s k n).1 from (this .univ).imp fun _ h k => h k (by simp)
  refine fun t => t.cons_induction_on ⟨.of has, nofun⟩ fun k t _ ⟨a, l⟩ => ?_
  obtain ⟨δ, tiny, c⟩ := (a.near.add (h k).neg).exists_convex
  refine ⟨a.plus (δ := δ) (a.near.add tiny).congr (c · |>.1) le_rfl, (Finset.forall_mem_cons ..).2 ⟨fun n => ?_, fun j m n => ?_⟩⟩
  · convert (c n).2 using 2; simp; abel
  · rw [show (a.a + δ) n - s j n = a.a n - s j n + δ n from add_sub_right_comm ..]; exact Divisors.add_mem (l j m n) (c n).1

def IsWide (g : Point) (I : W.Part) : Prop := ∀ a : p.Place g, Wide ((S.first a).part I)

variable {S a} in
theorem isWide_of (h : Wide ((S.first a).part I)) (k : I.IsTame g) : S.IsWide g I := fun b => by
  obtain ⟨c, l⟩ := exists_above a.has (s := (cond · a.a b.a)) (Bool.rec b.near a.near)
  obtain ⟨f, -, -, -, u⟩ := S.exists_step a c (l true)
  obtain ⟨f', inj, -, -, v⟩ := S.exists_step b c (l false)
  refine (Wide.top.meet f'.isMap (((h.map f.isMap).alike ⟨(u k).2, .of_le (u k).1⟩).alike ⟨.of_le (v k).1, (v k).2⟩)).alike
    ⟨.of_le (le_inf le_top ((Union.gc (HeartRankSequence.Space.gc _)).le_u_l _)), .of_frequently (Eventually.frequently ((eventually_mem _).mono fun A ⟨_, B, ⟨C, m, p⟩, q⟩ => ?_))⟩
  exact (within_principal.2 (((Within.rfl (x := C)).sup_le (inj.mono le_rfl bot_le)).mono (q.trans (((HeartRankSequence.Space.gc _).monotone_u p).trans
    fun n => (Submodule.comap_map_eq ..).le)) le_rfl)).mono le_rfl (principal_le_iff.2 m)

theorem err_eq (b : p.Place g) (hI : S.IsWide g I) (hJ : S.IsWide g J) (h : I.IsTame g) (k : J.IsTame g) (t) :
    (S.ray a).err t ((S.first a).part I) ((S.first a).part J) = (S.ray b).err t ((S.first b).part I) ((S.first b).part J) := by
  obtain ⟨c, l⟩ := exists_above a.has (s := (cond · a.a b.a)) (Bool.rec b.near a.near)
  obtain ⟨f, -, inj, onto, u⟩ := S.exists_step a c (l true)
  obtain ⟨f', -, inj', onto', v⟩ := S.exists_step b c (l false)
  exact (f.err_eq (hI c) (hJ c) (u h).1 (u k).1 inj onto (u h).2 (u k).2 t).symm.trans (f'.err_eq (hI c) (hJ c) (v h).1 (v k).1 inj' onto' (v h).2 (v k).2 t)

end Scene
end FormsAsCovers.Summit.Products.Spans
