import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Modules

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule
open Grand.Variety (ev od)
open scoped ENNReal NNReal
variable {R Λ : Type} [Sections R] [Ring Λ] {G : Gauge Λ} {δ δ' : ℝ≥0∞}

namespace Fixed
section
variable {V V' : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] (G) {X Y X' Y' : Submodule Λ V}

theorem le_of_inf (h : X ≤ X') (k : ∀ ξ ∈ X, ξ ∈ Y' → ξ ∈ Y) : G X Y ≤ G X' Y' :=
  (G.anti_right (Y' := X ⊓ Y') fun ξ m => k ξ m.1 m.2).trans ((G.self_inf ..).trans_le (G.mono_left h))

theorem through (X Y Z : Submodule Λ V) : G X Z ≤ G X Y + G (X ⊓ Y) Z := G.self_inf X Y ▸ G.triangle ..

theorem le_of_sup (h : X ≤ X' ⊔ Y) : G X Y ≤ G X' Y := (G.mono_left h).trans_eq (G.sup_self ..)

theorem kernel_le (f : V →ₗ[Λ] V') {X A L : Submodule Λ V} {X' A' L' B' : Submodule Λ V'} (a : A ≤ X) (x : X ≤ X'.comap f) (l : L ≤ L'.comap f) :
    G (X ⊓ L'.comap f) (A ⊓ B'.comap f ⊔ L) ≤ G X (A ⊔ L) + (G (A.map f) A' + G (A' ⊓ X' ⊓ L') B') := by
  refine (G.triangle _ (A ⊓ L'.comap f ⊔ L) _).trans (add_le_add (le_of_inf G inf_le_left fun ξ m k => ?_) ((G.sup_sup ..).trans ?_))
  · obtain ⟨u, i, v, j, rfl⟩ := mem_sup.1 k
    exact add_mem_sup ⟨i, (Submodule.add_mem_iff_left _ (l j)).1 m.2⟩ j
  rw [G.self, add_zero]
  refine (le_of_inf G le_rfl (Y := A ⊓ B'.comap f) (X := A ⊓ L'.comap f) (Y' := B'.comap f) fun ξ m k => ⟨m.1, k⟩).trans ?_
  rw [← G.map_left]
  refine (through G _ A' _).trans (add_le_add (G.mono_left (map_mono inf_le_left)) (G.mono_left ?_))
  rintro _ ⟨⟨ξ, m, rfl⟩, k⟩; exact ⟨⟨k, x (a m.1)⟩, m.2⟩

end

variable (U : SubquotientModule₂ ℚ R Λ) (𝓡 : Graded ℚ R) (L Rel : ℚ → Submodule Λ U.V)

structure IsAxis : Prop where
  laws : U.Over 𝓡
  stable : U.Stable 𝓡 L
  bot : U.bot ≤ L

variable (G) in
structure Holds (δ : ℝ≥0∞) (a b : ℚ) (s : R) : Prop where
  defect : G ((Rel a ⊓ U.part a).map (U.act a b s)) (Rel b) ≤ δ
  total : G (U.part a) (Rel a ⊓ U.part a ⊔ L a) ≤ δ
  single : G (Rel b ⊓ U.part b ⊓ L b) (U.bot b) ≤ δ

variable {U 𝓡 L Rel} {a b T : ℚ} {s s' : R}

theorem IsAxis.image (x : IsAxis U 𝓡 L) (m : s ∈ 𝓡.sec (b - a)) (h : Holds G U L Rel δ a b s) :
    G ((U.top a).map (U.act a b s)) (Rel b ⊓ (U.top a).map (U.act a b s) ⊔ L b) ≤ δ + δ := by
  refine (G.triangle _ ((Rel a ⊓ U.part a ⊔ L a).map (U.act a b s)) _).trans (add_le_add (le_trans (G.mono_left ?_) ((G.map_le ..).trans h.total)) ?_)
  · rintro _ ⟨ξ, k, rfl⟩; exact ⟨_, ⟨ξ, k, rfl⟩, x.laws.act_one m ξ⟩
  rw [Submodule.map_sup]
  refine (G.sup_sup ..).trans ?_
  rw [G.eq_zero (Y := L b) (map_le_iff_le_comap.2 (x.stable m)), add_zero]
  exact le_trans (le_of_inf G le_rfl fun ξ k r => ⟨r, map_mono (inf_le_right.trans x.laws.part_le) k⟩) h.defect

theorem IsAxis.formula (x : IsAxis U 𝓡 L) (m : s ∈ 𝓡.sec (b - a)) (m' : s' ∈ 𝓡.sec (b - T)) (h : Holds G U L Rel δ a b s) (h' : Holds G U L Rel δ T b s') :
    G (Rel T ⊓ U.part T ⊓ ((U.top a).map (U.act a b s) ⊔ L b).comap (U.act T b s')) (((U.top a).map (U.act a b s) ⊔ U.bot b).comap (U.act T b s')) ≤ 4 * δ := by
  rw [← G.map_left, show 4 * δ = δ + (δ + δ + δ) by ring]
  refine (through G _ (Rel b) _).trans (add_le_add ((G.mono_left (map_mono inf_le_left)).trans h'.defect) ?_)
  refine (through G _ (Rel b ⊓ (U.top a).map (U.act a b s) ⊔ L b) _).trans (add_le_add (le_trans (le_of_sup G ?_) (x.image m h)) ?_)
  · exact inf_le_left.trans ((map_le_iff_le_comap.2 inf_le_right).trans (sup_le_sup_left le_sup_right _))
  refine (le_of_sup G ?_).trans ((G.anti_right le_sup_right).trans h.single)
  rintro ξ ⟨⟨⟨η, k, e⟩, r⟩, z⟩
  have p : ξ ∈ U.part b := e ▸ x.laws.mem_part m' (x.laws.part_le k.1.2)
  obtain ⟨_, ⟨i, u, t, rfl⟩, v, j, rfl⟩ := mem_sup.1 z
  exact add_mem (mem_sup_right (mem_sup_left ⟨u, t, rfl⟩))
    (mem_sup_left ⟨⟨(Submodule.add_mem_iff_right _ i).1 r, (Submodule.add_mem_iff_right _ (x.laws.mem_part m t)).1 p⟩, j⟩)

end Fixed

namespace SubquotientModule₂
open Fixed
variable {N N' : SubquotientModule₂ ℚ R Λ} {𝓡 𝓡₁ : Graded ℚ R} {F F' : Set (Letter R)}

theorem Over.isAxis (h : N.Over 𝓡) (k : N'.Over 𝓡) (i) : IsAxis (N.prod N') 𝓡 (N.axis N' · i) := by
  refine ⟨h.prod k, ?_, ?_⟩ <;> cases i
  exacts [fun _ _ _ m _ x => ⟨trivial, k.bot m _ x.2⟩, fun _ _ _ m _ x => ⟨h.bot m _ x.1, trivial⟩, fun _ _ x => ⟨trivial, x.2⟩, fun _ _ x => ⟨x.1, trivial⟩]

theorem Over.alike (h : N.Over 𝓡) (const : ∀ c ∈ consts R, c ∈ 𝓡.sec 0) (G : Gauge Λ) : N.Alike N G 𝓡.letters 0 := by
  let Rel t := (N.bot t).comap (LinearMap.fst Λ N.V N.V - .snd Λ _ _)
  have keep {a b s} (m : s ∈ 𝓡.sec (b - a)) (X) : (Rel a ⊓ X).map ((N.prod N).act a b s) ≤ Rel b := map_le_iff_le_comap.2 fun ξ x =>
    show N.act a b s ξ.1 - N.act a b s ξ.2 ∈ N.bot b from map_sub (N.act a b s) .. ▸ h.bot m _ x.1
  refine ⟨Rel, ∅, Set.countable_empty, fun t ξ x => (N.bot t).sub_mem x.1 x.2, fun t c m _ => keep (by simpa using const c m) _,
    fun p m => ⟨(G.eq_zero (keep m _)).le, fun i => ⟨(G.eq_zero ?_).le, (G.eq_zero ?_).le⟩⟩⟩ <;> cases i
  · rintro _ ⟨ξ, x, rfl⟩
    exact mem_sup.2 ⟨_, ⟨by simp [Rel], (ξ.2, ξ.2), ⟨x.2, x.2⟩, rfl⟩, _, ⟨trivial, by simp⟩, add_sub_cancel ..⟩
  · rintro _ ⟨ξ, x, rfl⟩
    exact mem_sup.2 ⟨_, ⟨by simp [Rel], (ξ.1, ξ.1), ⟨x.1, x.1⟩, rfl⟩, _, ⟨by simp, trivial⟩, add_sub_cancel ..⟩
  · exact fun ξ x => ⟨((N.bot _).sub_mem_iff_left x.2.2).1 x.1.1, x.2.2⟩
  · exact fun ξ x => ⟨x.2.1, ((N.bot _).sub_mem_iff_right x.2.1).1 x.1.1⟩

namespace Alike

theorem mono (h : N.Alike N' G F δ) (sub : F' ⊆ F) (le : δ ≤ δ') : N.Alike N' G F' δ' :=
  let ⟨Rel, T, c, b, s, k⟩ := h
  ⟨Rel, T, c, b, s, fun p m => ⟨(k p (sub m)).1.trans le, fun i => ((k p (sub m)).2 i).imp (·.trans le) (·.trans le)⟩⟩

theorem along (p : ℚ → ℚ) (φ : R →ₒ R) (const : ∀ c ∈ consts R, φ c ∈ consts R) (h : N.Alike N' G ((fun l => ⟨p l.src, p l.tgt, φ l.val⟩) '' F) δ) :
    (N.along p φ).Alike (N'.along p φ) G F δ := by
  obtain ⟨Rel, T, c, b, s, k⟩ := h
  have e (t) : ((N.along p φ).prod (N'.along p φ)).part t = (N.prod N').part (p t) := by simp only [part, map_one]
  refine ⟨(Rel <| p ·), T, c, fun t => b (p t), fun t c m o => ?_, fun l m => ?_⟩ <;> simp only [e]
  exacts [s _ _ (const c m) (φ.lies_iff.2 o), k _ ⟨l, m, rfl⟩]

theorem alike_transferredModule {X : BoundedRowFormula R} {𝓓 B B'} (x : X.Over 𝓡 𝓡₁ 𝓓) (n : N.Over 𝓡) (n' : N'.Over 𝓡) (o : (X.transferredModule N B).Over 𝓡₁) (o' : (X.transferredModule N' B').Over 𝓡₁)
    (g : X.Gives N G 𝓓 δ B) (g' : X.Gives N' G 𝓓 δ B') (sub : F ⊆ 𝓡₁.letters) (deg : ∀ p ∈ F, p.tgt ∈ 𝓓) (h : N.Alike N' G (⋃ p ∈ F, X.letters p) δ) :
    (X.transferredModule N B).Alike (X.transferredModule N' B') G F (7 * δ) := by
  obtain ⟨Rel, T, c, -, stable, k⟩ := h
  let U := N.prod N'
  let U₁ := (X.transferredModule N B).prod (X.transferredModule N' B')
  have u : U.Over 𝓡 := n.prod n'
  have u₁ : U₁.Over 𝓡₁ := o.prod o'
  have top (t) : U₁.top t = (U.top X.src).map (U.act X.src X.T (X.θ t)) := (LinearMap.prodMap_map_prod ..).symm
  have part (t) : U₁.part t = U₁.top t := u₁.part_le.antisymm fun ξ m => ⟨ξ, m, by
    obtain ⟨η, -, rfl⟩ := (top t).le m
    exact (u.act_act (x.maps.mem (𝓡₁.one_mem' t)) (x.mem t) η).trans (by rw [x.fix])⟩
  have low {t ξ} (m : ξ ∈ U₁.part t) : ξ ∈ U.part X.T := by
    obtain ⟨η, j, rfl⟩ := (top t).le (u₁.part_le m); exact u.mem_part (x.mem t) j
  let Rel₁ t := Rel X.T ⊓ U₁.part t ⊔ U₁.bot t
  have split {t} : Rel₁ t ⊓ U₁.part t ≤ Rel X.T ⊓ U₁.part t ⊔ U₁.bot t := inf_le_left
  have act {a b s} (m : s ∈ 𝓡₁.sec (b - a)) : (Rel₁ a ⊓ U₁.part a).map (U₁.act a b s) ≤ (Rel X.T ⊓ U₁.part a).map (U₁.act a b s) ⊔ Rel₁ b :=
    (map_mono split).trans ((Submodule.map_sup ..).trans_le (sup_le_sup_left (le_sup_of_le_right (map_le_iff_le_comap.2 (u₁.bot m))) _))
  refine ⟨Rel₁, TestsBoundedBy.even ⁻¹' T, c.preimage TestsBoundedBy.even.injective, fun _ => le_sup_right, fun t c m off => ?_, fun p m => ?_⟩
  · obtain ⟨-, m₁, e⟩ := x.const m
    rw [← sub_self t] at m₁
    have m' : ev c ∈ consts R := by
      obtain ⟨g, e⟩ := exists_move_eq TestsBoundedBy.even c
      exact (congrArg (· ∈ consts R) e).mpr (CField.smul_const g m)
    refine (act m₁).trans (sup_le (map_le_iff_le_comap.2 fun ξ r => mem_sup_left ⟨?_, u₁.mem_part m₁ (u₁.part_le r.2)⟩) le_rfl)
    refine stable _ _ m' ((lies_move _ off).mono (by rintro _ ⟨s, m, rfl⟩; exact m)) ⟨ξ, ⟨r.1, low r.2⟩, ?_⟩
    refine (congrArg _ (u₁.eq_of_part r.2).symm).trans ((u.act_act (b := X.T) (by simpa using (x.const m').1) (x.maps.mem (𝓡₁.one_mem' t)) ξ).trans ?_)
    rw [← e]
  have holds {l} (j : l ∈ X.letters p) (i) : Holds G U (N.axis N' · i) Rel δ l.src l.tgt l.val :=
    have h := k l (Set.mem_biUnion m j); ⟨h.1, (h.2 i).1, (h.2 i).2⟩
  have axis (t i) : N.axis N' X.T i ≤ (X.transferredModule N B).axis (X.transferredModule N' B') t i := by
    cases i; exacts [prod_mono le_rfl (g'.bot t), prod_mono (g.bot t) le_rfl]
  refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
  · refine (le_of_sup G (act (sub m))).trans (le_trans (le_of_inf G (map_mono (f := U.act _ _ _) (inf_le_inf_left (Rel X.T) fun _ => low)) ?_)
      ((holds (.inl rfl) true).defect.trans (le_mul_of_one_le_left' (by norm_num))))
    rintro _ ⟨ξ, r, rfl⟩ j; exact mem_sup_left ⟨j, u₁.mem_part (sub m) (u₁.part_le r.2)⟩
  · have := (n.isAxis n' i).image (x.mem p.src) (holds (.inr (.inl rfl)) i)
    rw [← top, ← part] at this
    exact le_trans (G.anti_right (sup_le_sup (le_inf le_sup_left inf_le_right) (axis ..))) (this.trans (by rw [← two_mul]; gcongr; norm_num))
  have f := x.formula (deg p m)
  have key := (n.isAxis n' i).formula f.2 f.1 (holds (.inr (.inr (.inr rfl))) i) (holds (.inr (.inr (.inl rfl))) i)
  set φ := X.f p.tgt
  have val (Z Z') : ((U.top φ.src).map (U.act φ.src φ.tgt φ.E) ⊔ .prod Z Z').comap (U.act X.T φ.tgt φ.L) =
      (((N.top φ.src).map (N.act φ.src φ.tgt φ.E) ⊔ Z).comap (N.act X.T φ.tgt φ.L)).prod
        (((N'.top φ.src).map (N'.act φ.src φ.tgt φ.E) ⊔ Z').comap (N'.act X.T φ.tgt φ.L)) := by
    simp only [U, LinearMap.prodMap_map_prod, prod_sup_prod, LinearMap.prodMap_comap_prod]
  refine (le_of_sup G (X' := Rel X.T ⊓ U₁.part p.tgt ⊓ (X.transferredModule N B).axis (X.transferredModule N' B') p.tgt i) fun ξ r => ?_).trans ?_
  · obtain ⟨v, a, w, b, rfl⟩ := mem_sup.1 r.1.1
    exact add_mem_sup ⟨a, (Submodule.add_mem_iff_left _ ((o.isAxis o' i).bot _ b)).1 r.2⟩ b
  rw [show 7 * δ = δ + (4 * δ + (δ + δ)) by ring]
  refine (through G _ (((U.top φ.src).map (U.act φ.src φ.tgt φ.E) ⊔ N.axis N' φ.tgt i).comap (U.act X.T φ.tgt φ.L)) _).trans
    (add_le_add ?_ ((through G _ _ _).trans (add_le_add (le_trans (G.mono_left (by exact fun ξ r => ⟨⟨r.1.1.1, low r.1.1.2⟩, r.2⟩)) key) ?_)))
  · cases i <;> simp only [SubquotientModule₂.axis, val, sup_top_eq, comap_top]
    · refine le_trans (G.mono_left fun ξ r => ?_) ((G.prod ⊤ ..).trans_le ((add_le_add (G.self ⊤).le (g'.le (deg p m))).trans_eq (zero_add _)))
      exact ⟨trivial, (u₁.part_le r.1.2).2, r.2.2⟩
    · refine le_trans (G.mono_left fun ξ r => ?_) ((G.prod _ _ ⊤ ⊤).trans_le ((add_le_add (g.le (deg p m)) (G.self ⊤).le).trans_eq (add_zero _)))
      exact ⟨⟨(u₁.part_le r.1.2).1, r.2.1⟩, trivial⟩
  refine le_trans (G.mono_left fun ξ r => ?_) ((G.prod ..).trans_le (add_le_add (g.ge (deg p m)) (g'.ge (deg p m))))
  have a := u₁.part_le r.1.1.1.2; have b := (val ..).le r.2
  exact ⟨⟨a.1, b.1⟩, a.2, b.2⟩

end Alike
end SubquotientModule₂
end FormsAsCovers.Blur.ModuleRanks
