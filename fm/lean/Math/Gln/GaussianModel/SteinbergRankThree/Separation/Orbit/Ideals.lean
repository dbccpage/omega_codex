import Gln.GaussianModel.SteinbergRankThree.Separation.DiagonalIdeals
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Basic
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GroundFieldEmbeddings

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Surface Ω G P} {S' : Surface Ω' G P'} {F : S.Ground} {F' : S'.Ground} {I : Type} {V : Set G} {b C : ℝ}

namespace Frame

inductive Alike (T : I → Frame Ω G P) (U : I → Frame Ω' G P') (V : Set G) (b : ℝ) : Ω.Sub Unit → Ω'.Sub Unit → Prop
  | space (i) : Alike T U V b (T i).space (U i).space
  | D (i j) {ψ : Profile G} (s : tsupport ψ ⊆ V) (w : ∀ k, b * ψ.peak ≤ (U k).width) (n : i ≠ j := by decide) :
      Alike T U V b ((T i).D (T j) ψ) ((U i).D (U j) ψ)
  | inf {X Y X' Y'} : Alike T U V b X Y → Alike T U V b X' Y' → Alike T U V b (X ⊓ X') (Y ⊓ Y')
  | sup {X Y X' Y'} : Alike T U V b X Y → Alike T U V b X' Y' → Alike T U V b (X ⊔ X') (Y ⊔ Y')

def Passes (s : Set (Frame Ω G P)) (s' : Set (Frame Ω' G P')) (V : Set G) (b : ℝ) : Prop :=
  ∀ {n} (U : Fin n → Frame Ω' G P'), (∀ i, U i ∈ s') → (Pairwise fun i j => Disjoint (U i).sites (U j).sites) →
    ∃ T : Fin n → Frame Ω G P, (∀ i, T i ∈ s ∧ (U i).width = (T i).width) ∧ (Pairwise fun i j => Disjoint (T i).sites (T j).sites) ∧
      ∀ {X Y X' Y'}, Alike T U V b X Y → Alike T U V b X' Y' → (∀ i, Y ≤ (U i).space) → X ≤ X' → Y ≤ Y'

variable {s : Set (Frame Ω G P)} {s' : Set (Frame Ω' G P')}

theorem Passes.apart (p : Passes s s' V b) {n w} (U : Fin n → Frame Ω' G P') (a : Apart s' w (.ofFn U)) : (∀ {c}, c ≤ w → ∀ i, c ≤ (U i).width) ∧
    ∃ T, (∀ {c}, c ≤ w → Apart s c (.ofFn T)) ∧ ∀ {X Y X' Y'}, Alike T U V b X Y → Alike T U V b X' Y' → (∀ i, Y ≤ (U i).space) → X ≤ X' → Y ≤ Y' := by
  have w := List.forall_mem_ofFn_iff.1 a.wide
  have d := List.pairwise_ofFn.1 a.sites
  obtain ⟨T, m, d, h⟩ := p U (List.forall_mem_ofFn_iff.1 a.mem) fun _ _ n => n.lt_or_gt.elim (d ·) (d · |>.symm)
  exact ⟨fun l i => l.trans (w i), T, fun l => ⟨List.forall_mem_ofFn_iff.2 (m · |>.1),
    List.forall_mem_ofFn_iff.2 fun i => (m i).2 ▸ l.trans (w i), List.pairwise_ofFn.2 fun _ _ l => d l.ne⟩, h⟩

theorem Ideals.passes {W : Set G} (h : Ideals s W C) (p : Passes s s' V b) (v : V ∈ 𝓝 1) (n : 0 ≤ b) : Ideals s' (W ∩ V) (max C b) := by
  have cut {ε : Profile G} (p : 0 < ε 1) (s : tsupport ε ⊆ W) : ∃ η ≤ ε, 0 < η 1 ∧ tsupport η ⊆ W ∩ V := by
    obtain ⟨O, o, c, l⟩ := exists_mem_nhds_isClosed_subset v
    obtain ⟨ψ, one, k, -⟩ := exists_profile_nhds o
    exact ⟨ε ⊓ ψ, inf_le_left, by simpa [one.self_of_nhds], Set.subset_inter ((Divisor.tsupport_subset inf_le_left).trans s)
      ((Divisor.tsupport_subset inf_le_right).trans ((closure_minimal k c).trans l))⟩
  constructor <;> simp only [Set.subset_inter_iff] at cut ⊢
  · intro ψ φ a c d
    obtain ⟨w, h⟩ := h.disjoint a.1 c.1 d
    refine ⟨w ⊔ (b * ψ.peak ⊔ b * φ.peak), fun U U' k => ?_⟩
    obtain ⟨w, T, k, l⟩ := p.apart ![U, U'] k
    exact l (.inf (.space 0) (.space 1)) (.sup (.D 0 1 a.2 (w (by simp))) (.D 0 1 c.2 (w (by simp)))) (by simp) (h _ _ (k le_sup_left))
  · intro α β χ U₀ U₁ U₂ a c d e k
    obtain ⟨w, T, k, l⟩ := p.apart ![U₀, U₁, U₂] k
    have := α.peak_nonneg; have := β.peak_nonneg; have := χ.peak_nonneg
    replace w {t} (l : t ≤ α.peak + β.peak + χ.peak) := w (c := b * t) (by grw [l]; gcongr; simp)
    exact l (.inf (.D 0 2 d.2 (w (by linarith))) (.space 1)) (.sup (.D 0 1 a.2 (w (by linarith))) (.D 1 2 c.2 (w (by linarith))))
      (by simp [Fin.forall_fin_succ, inf_le_of_left_le]) (h.triangle a.1 c.1 d.1 e (k (by gcongr; simp)))
  · intro ψ φ χ a c e
    have x : tsupport χ ⊆ V := fun u m => by_contra fun k => (e u m).not_ge <| by
      simp [image_eq_zero_of_notMem_tsupport (mt (@a.2 u) k), image_eq_zero_of_notMem_tsupport (mt (@c.2 u) k), χ.nonneg]
    obtain ⟨ε, w, q, e, h⟩ := h.mul_le a.1 c.1 e
    obtain ⟨η, le, q, e⟩ := cut q e
    refine ⟨η, w ⊔ (b * ψ.peak ⊔ b * φ.peak ⊔ b * χ.peak ⊔ b * η.peak), q, e, fun U₀ U₀' U₁ U₁' k => ?_⟩
    obtain ⟨w, T, k, l⟩ := p.apart ![U₀, U₀', U₁, U₁'] k
    exact l (.inf (.D 0 1 a.2 (w (by simp))) (.D 2 3 c.2 (w (by simp))))
      (.sup (.D 0 1 x (w (by simp))) (.sup (.D 0 2 e.2 (w (by simp))) (.D 1 3 e.2 (w (by simp)))))
      (by simp [Fin.forall_fin_succ, inf_le_of_left_le, inf_le_of_right_le]) ((h _ _ _ _ (k le_sup_left)).trans
        (sup_le_sup_left (sup_le_sup (D_anti _ _ le) (D_anti _ _ le)) _))
  · intro ψ O o a c
    obtain ⟨χ, ε, w, x, q, e, h⟩ := h.le_mul o a c.1
    obtain ⟨η, le, q, e⟩ := cut q e
    refine ⟨χ, η, w ⊔ (b * ψ.peak ⊔ b * χ.peak ⊔ b * η.peak), x, q, e, fun U₀ U₀' U₁ U₁' k => ?_⟩
    obtain ⟨w, T, k, l⟩ := p.apart ![U₀, U₀', U₁, U₁'] k
    exact l (.inf (.D 0 1 (x.trans c.2) (w (by simp))) (.inf (.space 2) (.space 3)))
      (.sup (.inf (.D 0 1 (a.trans c.2) (w (by simp))) (.D 2 3 (a.trans c.2) (w (by simp)))) (.sup (.D 0 2 e.2 (w (by simp))) (.D 1 3 e.2 (w (by simp)))))
      (by simp [Fin.forall_fin_succ, inf_le_of_left_le, inf_le_of_right_le]) ((h _ _ _ _ (k le_sup_left)).trans
        (sup_le_sup_left (sup_le_sup (D_anti _ _ le) (D_anti _ _ le)) _))

theorem passes_copies [IsRich Ω] {s'} (move : ∀ T ∈ s, ∀ g, T.move g ∈ s) (l : ∀ U ∈ s', ∃ T ∈ s, T.IsCopy U) : Passes s s' .univ 0 := fun {n} U m d => by
  choose L f c using fun a => l _ (m a)
  obtain ⟨g, k, -⟩ := exists_copies (Fin n) Set.countable_empty (Set.countable_iUnion fun a => (L a).countable) Set.countable_empty (by simp)
  have i (a) : g a '' (L a).sites ⊆ g a '' ⋃ a, (L a).sites := Set.image_mono (Set.subset_iUnion_of_subset a le_rfl)
  have r : AreCopies (fun a => (L a).move (g a)) U ∅ :=
    { copy a := (IsCopy.move ..).symm.trans (c a), left a b n := (k.pairwise n).mono (i a) (i b), right := d }
  have same {T X Y} (a : Alike T U .univ 0 X Y) : Same T U ∅ X Y := by induction a <;> same_expr
  exact ⟨_, fun a => ⟨move _ (f a) _, (c a).width⟩, r.left, fun a b l => r.le (same a) (same b) (by simpa [joint])⟩

theorem Alike.hom (f : F.Hom F') {T : I → Frame Ω G P} (m : ∀ i, T i ∈ F.frames) (d : Pairwise fun i j => Disjoint (T i).sites (T j).sites) {X Y}
    (a : Alike T (fun i => f.frame (T i)) S.nhd S.bound X Y) : F.const X ∧ f.emb X = Y := by
  induction a with
  | space i => exact ⟨F.const_space (m i), f.map_space (m i)⟩
  | @D i j ψ s w n =>
    have k i : S.Fits (T i) ψ := ⟨F.subset (m i), s, by simpa [f.width_eq (m i)] using w i⟩
    exact ⟨F.const_D (m i) (m j) (d n) (k i) (k j), by simpa using f.map_D (m i) (m j) (d n) (k i) (k j)⟩
  | inf _ _ a b => exact ⟨F.const.inf a.1 b.1, by rw [f.emb.map_inf a.1 b.1, a.2, b.2]⟩
  | sup _ _ a b => exact ⟨F.const.sup a.1 b.1, by rw [f.emb.map_sup a.1 b.1, a.2, b.2]⟩

theorem Alike.symm {T : I → Frame Ω G P} {U : I → Frame Ω' G P'} {X Y} (a : Alike T U V b X Y) (e : ∀ i, (U i).width = (T i).width) : Alike U T V b Y X :=
  a.rec .space (fun i j _ s w n => .D i j s (fun k => e k ▸ w k) n) (fun _ _ => .inf) fun _ _ => .sup

theorem Passes.ideals (p : Passes s S'.frames V b) (v : V ∈ 𝓝 1) (n : 0 ≤ b) : (∃ V ∈ 𝓝 1, ∃ C, Ideals s V C) → S'.Ideals :=
  fun ⟨_, w, _, h⟩ => ⟨_, inter_mem w v, _, h.passes p v n⟩

end Frame

namespace Surface.Ideals
open SteinbergRankThree.Frame

theorem of_copies [IsRich Ω] {s : Set (Frame Ω G P)} (h : ∃ V ∈ 𝓝 1, ∃ C, Frame.Ideals s V C) (move : ∀ T ∈ s, ∀ g, T.move g ∈ s)
    (l : ∀ U ∈ S.frames, ∃ T ∈ s, T.IsCopy U) : S.Ideals := Passes.ideals (passes_copies move l) univ_mem le_rfl h

protected theorem full [IsRich Ω] (h : S.Ideals) : S.full.Ideals := of_copies h (fun _ => S.move_mem) fun _ => id

theorem hom (h : S.Ideals) (f : F.Hom F') (l : S'.frames ⊆ f.frame '' F.frames) : S'.Ideals := by
  refine Passes.ideals (fun U k d => ?_) S.nhd_mem S.bound_pos.le h
  choose T m e using fun i => l (k i)
  obtain rfl := funext e
  simp only [f.sites_eq (m _)] at d
  refine ⟨T, fun i => ⟨F.subset (m i), by simpa using f.width_eq (m i)⟩, d, fun a b _ => ?_⟩
  obtain ⟨x, rfl⟩ := a.hom f m d
  obtain ⟨y, rfl⟩ := b.hom f m d
  exact f.emb.mono x y

protected theorem ext [IsRich Ω] (h : S.Ideals) (e : S.Ext S') (l : S'.frames ⊆ e.frame '' S.frames) : S'.Ideals := h.hom (e.toHom S.ground) l

theorem of_hom (h : S'.Ideals) (f : F.Hom F') (l : S.frames ⊆ F.frames) : S.Ideals := by
  refine Passes.ideals (fun T m d => ?_) S.nhd_mem S.bound_pos.le h
  replace m i := l (m i)
  have e i : (T i).width = (f.frame (T i)).width := by simp [f.width_eq (m i)]
  refine ⟨_, fun i => ⟨F'.subset (f.mem (m i)), e i⟩, by simpa only [f.sites_eq (m _)], fun a b _ => ?_⟩
  obtain ⟨x, rfl⟩ := (a.symm e).hom f m d
  obtain ⟨y, rfl⟩ := (b.symm e).hom f m d
  exact (f.emb.le_iff x y).1

end Surface.Ideals
end SteinbergRankThree
