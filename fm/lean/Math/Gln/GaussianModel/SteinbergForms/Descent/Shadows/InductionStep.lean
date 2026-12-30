import Gln.GaussianModel.SteinbergForms.Descent.Shadows.ChainMapSupremum
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.SectionRank

noncomputable section
namespace SteinbergForms.Descent.Shadow
open GaussianFoundations Lin.Sub Maass Filter Topology

variable {I Λ : Type} [DecidableEq I] {k : I} {S : Finset I}

section
variable {Ω : Lin} (E : Cx Ω (Finset I)) (k : I)

abbrev tails : Cx Ω (Finset I) := E.comap (·.erase k) fun _ _ => Finset.erase_subset_erase k

abbrev heads : Cx Ω (Finset I) := E.comap (insert k) fun _ _ => Finset.insert_subset_insert k

def ofTails : (tails E k).Hom E := ⟨1, by simp, fun h => by simpa using E.mono _ (Finset.erase_subset ..) h⟩

abbrev upper : Cx Ω (Finset I) :=
  { E with
    sub n S := if k ∈ S then E.sub n S else ⊥
    mono n S T l := by by_cases m : k ∈ S; exacts [by simpa [m, l m] using E.mono n l, by simp [m]]
    d_mem {n S x} h := by split_ifs at h ⊢; exacts [E.d_mem h, by simp_all]
    bounded := E.bounded.mono fun _ h _ => by simp [h] }

theorem h_upper [Ranked Ω] (n S) : (upper E k).h n S = if k ∈ S then E.h n S else 0 := by split <;> simp [Cx.h, Cx.cycles, Cx.bounds, *]

variable {E k}

theorem isIn_upper {P} (e : E.In P) (k) : (upper E k).In P := fun n S => by dsimp only; split; exacts [e n S, Class.bot _]

theorem exists_tails [Ranked Ω] {K : Kernel Ω I Λ} (c : k ∉ K.coins) (m : k ∉ S) {j n U} (l : U ≤ ((value K E).twist j).cycles n S) :
    ∃ V ≤ ((value K (tails E k)).twist j).cycles n (insert k S), V.map (onMap K (ofTails E k)).mat = U ∧ (∀ P : Class Ω, P U → P V) ∧
      rk (((value K (tails E k)).twist j).cycles n (insert k S)) - rk V = rk (((value K E).twist j).cycles n S) - rk U := by
  have e : ((K.twist j).act (tails E k)).cycles n (insert k S) = ((K.twist j).act E).cycles n S := by
    have (a : K.κ) : (insert k S \ K.coins ∪ K.corner a).erase k = S \ K.coins ∪ K.corner a := by have := K.corner_subset a; grind
    simp only [Cx.cycles, this]
  have f (U : Ω.Sub (E.ι × K.κ)) : U.map (K.toTest.actHom (ofTails E k)).mat = U := by ext; simp [Test.actHom, ofTails]
  exact ⟨U, l.trans e.ge, f U, fun _ => id, congrArg (rk · - rk U) e⟩

end

variable {Ω : ℕ → Lin} [∀ i, Tensor (Ω i)] {X : Scene Ω I}

theorem Probe.exists_upper (p : Probe Λ X) (c : ∀ i, k ∉ (p.K i).coins) (m : k ∉ p.S) (j) {A E : Obj X} (f : A.Hom E) :
    ∃ (D : Obj X) (d : D.Hom E), ∀ n, p.h n D = 0 ∧ h ⟨p.K, p.c, j, insert k p.S⟩ n D = h ⟨p.K, p.c, j, insert k p.S⟩ n A ∧
      rank ⟨p.K, p.c, j, insert k p.S⟩ n d = rank ⟨p.K, p.c, j, insert k p.S⟩ n f := by
  have e i : Same (p.K i) (upper (A.cx i) k).sub (A.cx i).sub (insert k p.S) (insert k p.S) := fun _ _ _ => ite_eq_left (by simp [c])
  refine ⟨⟨fun i => upper (A.cx i) k, fun i => isIn_upper (A.isIn i) k, A.bounded.imp fun _ h => h.mono fun i h n S => (h n S).trans' <| by
    gcongr; rw [h_upper]; split; exacts [le_rfl, Cx.h_nonneg ..]⟩,
    fun i => ⟨(f i).mat, (f i).comm, fun h => (f i).mem (by dsimp only at h; split_ifs at h <;> simp_all)⟩, fun n => ⟨?_, ?_, ?_⟩⟩
  · refine (tendsto_const_nhds.congr fun i => ?_).limUnder_eq
    rw [h_value_eq_zero (K := p.K i) (S := p.S) (E := upper (A.cx i) k) _ _ fun _ R l => ite_eq_right (by have := c i; grind), mul_zero]
  · exact congrArg (limUnder _) (funext fun i => congrArg (_ * ·) (h_same _ n (A.cx i) (e i)))
  · exact congrArg (limUnder _) (funext fun i => congrArg (_ * ·) (rank_same (f i) _ n _ (fun _ => rfl) (e i) fun _ _ _ => rfl))

variable [∀ i, Complete (Ω i)] [∀ i, IsRich (Ω i)] [DecidableEq Λ] [Finite I] {C : ∀ i, CoinSiteAssignment (Ω i) I}

variable (X C) in
def Scene.Over : Prop := ∀ i, ∃ P, (∀ k, Movable ((C i).sites k) P) ∧ X.P i = (C i).within P

structure Ready (C : ∀ i, CoinSiteAssignment (Ω i) I) (X : Scene Ω I) (K : ∀ i, Kernel (Ω i) I Λ) (s : ∀ i, Form (Ω i) Λ) (k : I) (l : Λ) (v : ℕ → ℕ)
    (Q : ℕ → Set Site) (ε : ℕ → ℝ) (μ : ℝ) : Prop where
  classes : X.Over C
  new (i) : k ∉ (K i).coins
  line (i) : ∃ g, s i = .line l (v i) g
  large : Tendsto (fun i => (v i : ℝ)) X.𝒰 atTop
  small : Tendsto ε X.𝒰 (𝓝 0)
  rk_eq (i) : rk (s i).sub = μ
  generic (i) : Generic ((C i).sites k) ((C i).spare k) (Q i) ((C i).swap k) (s i).sub (ε i)
  countable (i) : (Q i).Countable
  disjoint (i) : Disjoint (Q i) ((C i).sites k ∪ (C i).spare k)
  off (i S) : X.P i S ≤ On (Q i)ᶜ
  kernel (i) : On ((C i).sites k ∪ (C i).spare k ∪ Q i)ᶜ (K i).sub

namespace Ready
variable {K : ∀ i, Kernel (Ω i) I Λ} {s : ∀ i, Form (Ω i) Λ} {l : Λ} {v : ℕ → ℕ} {Q : ℕ → Set Site} {ε : ℕ → ℝ} {μ δ : ℝ} (h : Ready C X K s k l v Q ε μ)
  {c : ℕ → NNReal} {j : ℕ → Λ → ℤ} (m : k ∉ S)
include h

theorem isIn (E : Obj X) (i) : (E.cx i).In (C i).cls := let ⟨_, _, e⟩ := h.classes i; fun n S => ((e ▸ E.isIn i) n S).1

include m

theorem off_value (E : Obj X) (i j n) : On ((C i).sites k ∪ (C i).spare k ∪ Q i)ᶜ ((value (K i) (E.cx i)).sub j n S) :=
  value_mem (h.kernel i) (fun n R r => Set.compl_union .. ▸
    On.inter (CoinSiteAssignment.off_of_cls (h.isIn E i n _) (by have := h.new i; grind)) (h.off i _ (E.isIn i n _))) j n

theorem indep (E : Obj X) (i j n) : Indep ((value (K i) (E.cx i)).sub j n S) (s i).sub :=
  On.indep (h.off_value m E i j n) (h.generic i).on_sites (Set.disjoint_compl_left_iff_subset.2 (by grind))

open Probe in
theorem hall (a : Along (X := X) ⟨K, c, fun i => j i - (s i).width, insert k S⟩ l v) (n) (E : Obj X) {R}
    (t : Tendsto (fun i => c i * arrowRank (value (K i) (E.cx i)) (s i) (j i) k n S) X.𝒰 (𝓝 R)) (d : 0 < δ) : ∃ (A : Obj X) (f : A.Hom E),
      μ * (Probe.h ⟨K, c, fun i => j i - (s i).width, S⟩ n E - Probe.rank ⟨K, c, fun i => j i - (s i).width, S⟩ n f) +
        Probe.rank ⟨K, c, j, insert k S⟩ n f ≤ R + δ := by
  choose P mov eP using h.classes
  have off i (S : Finset I) : X.P i (S.erase k) ≤ On ((C i).sites k)ᶜ := eP i ▸ fun _ _ _ x => (((C i).cls_iff.1 x.1) k).2 (by simp)
  let F : Obj X := ⟨fun i => tails (E.cx i) k, fun i n S => eP i ▸ ⟨(C i).cls_mono (S.erase_subset k) (h.isIn E i n _), ((eP i ▸ E.isIn i) n _).2⟩,
    E.bounded.imp fun _ h => h.mono fun _ h n S => h n (S.erase k)⟩
  let f : F.Hom E := fun i => ofTails (E.cx i) k
  have oF : ∀ i n S, On ((C i).sites k)ᶜ ((F.cx i).sub n S) := fun i n S => off i S (E.isIn i n _)
  have oK i : On ((C i).sites k)ᶜ (K i).sub := On.mono (h.kernel i) (by grind)
  have e i : j i - (s i).width + Pi.single l (v i : ℤ) = j i := by obtain ⟨g, e⟩ := h.line i; simp [e]
  have same i : ((value (K i) (F.cx i)).twist (j i - (s i).width)).h n (insert k S) = ((value (K i) (E.cx i)).twist (j i - (s i).width)).h n S :=
    h_same _ n (E.cx i) fun _ _ _ => congrArg _ (by have := h.new i; grind)
  have (i : ℕ) : ∃ U : Ray (value (K i) (F.cx i)) l (j i - (s i).width) n (insert k S), On ((C i).sites k)ᶜ (U.sub 0) ∧
      (μ - ε i) * (⊤ ⊔ U).rank 0 - μ * U.rank 0 + (U.push (onMap _ (f i))).rank (v i) ≤ arrowRank (value (K i) (E.cx i)) (s i) (j i) k n S := by
    obtain ⟨U, -, z, o, -, b⟩ := cost_exists_le_arrowRank_add (F := value (K i) (E.cx i)) (S := S) (j i) n (h.generic i) (h.countable i) (h.countable i) (h.disjoint i)
      (fun j n S => ⟨value_mem ((C i).fits_of_off (On.mono (h.kernel i) (by grind))) (fun n _ _ => ((C i).cls_iff.1 (h.isIn E i n _) k).1) j n,
        value_mem (On.mono (h.kernel i) (by grind)) (fun n _ _ => by simpa using h.off i _ (E.isIn i n _)) j n⟩)
      fun j n => On.mono (h.off_value m E i j n) (by grind)
    obtain ⟨V, z, u, cls, r⟩ := exists_tails (h.new i) m z
    refine ⟨.span V (by simpa [Cx.cycles] using z), Class.sup _ (cls _ o) (Class.map _ (value_mem (oK i) (fun _ _ _ => oF i _ _) _ _)), ?_⟩
    generalize_proofs p
    have x : ((Ray.span V p).push (onMap _ (f i))).rank (v i) ≤
        exc ((U.left _).map (mult _ (s i))) (((value (K i) (E.cx i)).twist (j i)).bounds n (insert k S)) := by
      show exc (Lin.Sub.map _ (_ ⊔ _)) _ ≤ _
      grw [Lin.Sub.map_sup, excess_sup_le₂, excess_eq_zero₂.2 (((onMap (K i) (f i)).twist _).map_bounds n (insert k S)), add_zero, 
        Function.Semiconj.iterate_right (Ray.map_grow (l := l) (onMap (K i) (f i))) (v i) V, e]
      obtain ⟨g, e⟩ := h.line i
      exact excess_mono₃ (e ▸ u ▸ grow_le_mult g _) le_rfl
    have y : (⊤ ⊔ Ray.span V p).rank 0 - (Ray.span V p).rank 0 ≤
        rk (((value (K i) (tails (E.cx i) k)).twist (j i - (s i).width)).cycles n (insert k S)) - rk V := by
      rw [top_sup_eq, Ray.rank, Ray.rank, sub_sub_sub_cancel_right]
      exact sub_le_sub (by simp [Ray.top_sub, Cx.cycles]) (rk_mono le_sup_left)
    have w : (⊤ ⊔ Ray.span V p).rank 0 = ((value (K i) (E.cx i)).twist (j i - (s i).width)).h n S := by simp [Ray.rank_top, ← same, F]
    rw [cost, ← r, h.rk_eq, ← w] at b
    linear_combination b + x + mul_le_mul_of_nonneg_left y (h.rk_eq i ▸ rk_nonneg _)
  choose U oU b using this
  obtain ⟨B, g, oB, best⟩ := a.sup (A := fun i => (C i).sites k) (fun i => (C i).countable_sites k) oK
    (fun i S => eP i ▸ Movable.inf (((C i).moves_cls k).mono fun _ h _ _ _ x => h ‹_› ((C i).cls_mono (S.subset_insert k) x)) (mov i k))
    h.large oF f U oU (h.rk_eq 0 ▸ rk_nonneg _) d
  have b := le_of_tendsto_of_tendsto' ((((h.small.const_sub μ).mul (a.zero.tendsto (n := n) (E := F) ⊤)).sub ((a.zero.tendsto (E := F) U).const_mul μ)).add
    (a.tendsto (push f U))) t fun i => le_of_eq_of_le (by simp [push]; ring) (mul_le_mul_of_nonneg_left (b i) (c i).coe_nonneg)
  let B' : Obj X := ⟨fun i => heads (B.cx i) k, fun i n S => eP i ▸ ⟨(C i).cls_iff.2 fun l => ((C i).cls_iff.1 (h.isIn B i n _) l).imp_right fun x y => by
    by_cases e : l = k; exacts [e ▸ oB i n _, x (by simp [e, y])], ((eP i ▸ B.isIn i) n _).2⟩, B.bounded.imp fun _ h => h.mono fun _ h n S => h n (insert k S)⟩
  let g' : B'.Hom E := fun i => ⟨(g i).mat, (g i).comm, fun x => (E.cx i).mono _ (Finset.erase_insert_subset ..) ((g i).mem x)⟩
  have x i : ((onMap (K i) (g' i)).twist (j i - (s i).width)).rank n S = ((onMap (K i) (g i)).twist (j i - (s i).width)).rank n (insert k S) :=
    have := h.new i; rank_same (g i) _ n _ (fun _ => rfl) (fun _ _ _ => congrArg _ (by grind)) fun _ _ _ => congrArg ((E.cx i).sub _) (by grind)
  have y i : ((onMap (K i) (g' i)).twist (j i)).rank n (insert k S) = ((onMap (K i) (f.comp g i)).twist (j i)).rank n (insert k S) :=
    have := h.new i; rank_same (f.comp g i) _ n _ (fun x => ((Mat.comp_app ..).trans (Mat.one_app _)).symm) (fun _ _ _ => congrArg _ (by grind)) fun _ _ _ => rfl
  refine ⟨B', g', ?_⟩
  rw [size_top] at b; rw [size_push, size_push] at best
  simp only [Probe.h, Probe.rank, x, y, ← same] at b best ⊢
  have z i : j i - (s i).width + Pi.single l (((0 : ℕ → ℕ) i : ℕ) : ℤ) = j i - (s i).width := by simp
  simp only [z] at b
  conv at best => rhs; lhs; lhs; enter [2, 2, i]; rw [z]
  conv at best => rhs; lhs; rhs; enter [2, i]; rw [e]
  linarith

open Probe in
theorem glued (a : Along (X := X) ⟨K, c, fun i => j i - (s i).width, insert k S⟩ l v) (t₀ : Tame (X := X) ⟨K, c, fun i => j i - (s i).width, S⟩)
    (t₁ : Tame (X := X) ⟨K, c, j, insert k S⟩) {K' : ∀ i, Kernel (Ω i) I Λ} (iso : ∀ i, Nonempty ((K' i).Iso ((K i).cone (s i) {k}))) :
    ∃ R, Glued (X := X) ⟨K', c, j, S⟩ ⟨K, c, fun i => j i - (s i).width, S⟩ ⟨K, c, j, insert k S⟩ μ R := by
  have le n (E : Obj X) i := arrowRank_le (j i) n m (h.indep m E i _)
  have t n (E : Obj X) := tendsto_of_le (t₁ n E) (fun i => mul_nonneg (c i).coe_nonneg (exc_nonneg _ _))
    (a := fun i => c i * arrowRank (value (K i) (E.cx i)) (s i) (j i) k n S) fun i => by grw [(le n E i).2]
  have lim n (E : Obj X) := (((t₁ n E).sub (t n E)).add (((t₀ (n + 1) E).const_mul μ).sub (t (n + 1) E))).congr
    (f₂ := fun i => c i * ((value (K' i) (E.cx i)).twist (j i)).h n S) fun i => by
      rw [show ((value (K' i) (E.cx i)).twist (j i)).h = ((value ((K i).cone (s i) {k}) (E.cx i)).twist (j i)).h from ((iso i).some.act _).h_eq _,
        h_coin _ _ (h.new i), h_arrow _ _ m (h.indep m E i _), h.rk_eq]; ring
  refine ⟨fun n E => limUnder X.𝒰 fun i => c i * arrowRank (value (K i) (E.cx i)) (s i) (j i) k n S,
    fun n E => tendsto_nhds_limUnder ⟨_, lim n E⟩, fun n E => (lim n E).limUnder_eq,
    fun n E => ge_of_tendsto' (t n E) fun i => mul_nonneg (c i).coe_nonneg (exc_nonneg _ _),
    fun n E => ⟨le_of_tendsto_of_tendsto' (t n E) ((t₀ n E).const_mul μ) fun i => ?_, le_of_tendsto_of_tendsto' (t n E) (t₁ n E) fun i => by grw [(le n E i).2]⟩,
    fun n A E f => ?_, fun n E _ => h.hall m a n E (t n E)⟩
  · rw [← h.rk_eq i]; linear_combination (c i : ℝ) * (le n E i).1
  have k i := h.rk_eq i ▸ arrowRank_natural (k := k) (j i) n (h.indep m A i _) (h.indep m E i _) (onMap _ (f i))
  have u := ((t₀ n E).sub (t₀.rank n f)).const_mul μ
  exact ⟨le_of_tendsto_of_tendsto' (t n E) (u.add (t₁.rank n f)) fun i => by linear_combination (c i : ℝ) * (k i).1,
    le_of_tendsto_of_tendsto' (t n E) (u.add (t n A)) fun i => by linear_combination (c i : ℝ) * (k i).2.1,
    le_of_tendsto_of_tendsto' (t n A) ((t n E).add ((t₁ n A).sub (t₁.rank n f))) fun i => by linear_combination (c i : ℝ) * (k i).2.2⟩

end Ready
end SteinbergForms.Descent.Shadow
