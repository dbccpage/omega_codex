import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.UltraproductRanks
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.RanksOnThinStars

noncomputable section
namespace SteinbergForms.Cycle.Flat
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Minors.Modules
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P V V' C C' I J : Type} [MulAction G P] {S : Variety Ω G P} {R R' : Set Site} {w : V → Width}
  {π : V → C} {p : Set V} {ψ : Cell G} {X : (V → Frame Ω G P) → Ω.Sub Unit} {Q : Ω.Sub Unit}

theorem small_star (s : S.Small ψ) : S.Small ψ.star := s.imp fun _ => .imp fun _ h =>
  h.symm.imp (fun h u m => by simpa using h u⁻¹ (by simpa [Cell.supp_star_eq] using m)) fun h u m => h _ (by simpa [Cell.supp_star_eq] using m)

theorem small_about (s : ψ.supp ⊆ S.nhd) (g) : S.Small (ψ.about g) := ⟨1, g⁻¹, .inl fun _ m => s (by simpa [Cell.supp_about_eq] using m)⟩

inductive Expr (S : Variety Ω G P) (R : Set Site) (w : V → Width) (π : V → C) (p : Set V) : ((V → Frame Ω G P) → Ω.Sub Unit) → Prop
  | const {Y} : On R Y → Expr S R w π p fun _ => Y
  | outer {v Z ψ} : v ∈ p → Z ∈ S.frames ∧ Z.sites ⊆ R → S.Small ψ → S.bound • ψ.peak ≤ w v → S.bound • ψ.peak ≤ Z.width → Expr S R w π p fun A => (A v).D Z ψ
  | inner {v u ψ} : v ∈ p → u ∈ p → π v ≠ π u → S.Small ψ → S.bound • ψ.peak ≤ w v → S.bound • ψ.peak ≤ w u → Expr S R w π p fun A => (A v).D (A u) ψ
  | sup {X Y} : Expr S R w π p X → Expr S R w π p Y → Expr S R w π p fun A => X A ⊔ Y A

namespace Expr

theorem finsetSup {s : Finset I} {X : (V → Frame Ω G P) → I → Ω.Sub Unit} (h : ∀ i ∈ s, Expr S R w π p (X · i)) : Expr S R w π p fun A => s.sup (X A) := by
  induction s using cons_induction with
  | empty => exact .const (Class.bot _)
  | cons i s n j => rw [forall_mem_cons] at h; simpa only [sup_cons] using h.1.sup (j h.2)

theorem subst (h : Expr S R w π p X) (f : V → V' ⊕ Frame Ω G P) {w' : V' → Width} {π' : V' → C'} {p'} (l : R ⊆ R')
    (a : ∀ v ∈ p, ∀ u, f v = .inl u → u ∈ p' ∧ w v ≤ w' u) (b : ∀ v ∈ p, ∀ Z, f v = .inr Z → (Z ∈ S.frames ∧ Z.sites ⊆ R') ∧ w v ≤ Z.width)
    (c : ∀ v u v' u', f v = .inl v' → f u = .inl u' → π' v' = π' u' → π v = π u) : Expr S R' w' π' p' fun A => X fun v => (f v).elim A id := by
  induction h with
  | const o => exact .const (On.mono o l)
  | sup _ _ i j => exact i.sup j
  | @outer v Z ψ m z s x y =>
    rcases e : f v with u | T <;> simp only [e]
    exacts [.outer (a v m u e).1 (z.imp_right (·.trans l)) s (x.trans (a v m u e).2) y, .const (on_D (T := T) (b v m T e).1.2 (z.2.trans l))]
  | @inner v u ψ m k n s x y =>
    rcases e : f v with v' | T <;> rcases g : f u with u' | Z <;> simp only [e, g]
    · exact .inner (a v m _ e).1 (a u k _ g).1 (mt (c _ _ _ _ e g) n) s (x.trans (a v m _ e).2) (y.trans (a u k _ g).2)
    · exact .outer (a v m _ e).1 (b u k _ g).1 s (x.trans (a v m _ e).2) (y.trans (b u k _ g).2)
    · simpa using Expr.outer (π := π') (a u k _ g).1 (b v m _ e).1 (small_star s) (ψ.peak_star ▸ y.trans (a u k _ g).2) (ψ.peak_star ▸ x.trans (b v m _ e).2)
    · exact .const (on_D (T := T) (Z := Z) (b v m _ e).1.2 (b u k _ g).1.2)

theorem congr (h : Expr S R w π p X) {A B} (e : ∀ v ∈ p, A v = B v) : X A = X B := by induction h <;> simp only [*]

theorem plain [Fintype V] (h : Expr S R w π p X) {A : Tuple Ω G P V} (d : Disjoint R A.sites) : Plain (factors A) (X A.frame) := by
  induction h with
  | const o => exact .off o fun i => d.mono_right (A.subset_sites i)
  | sup _ _ i j => exact i.sup j
  | outer _ z => exact .D (.inl ⟨_, rfl⟩) (.inr (d.mono_left z.2)) _
  | inner => exact .D (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) _

theorem same [Fintype V'] (h : Expr S R w π p X) (A B : V' → Frame Ω G P) (f : V → V') : Frame.Same A B R (X (A ∘ f)) (X (B ∘ f)) := by
  induction h with
  | const o => exact .const o
  | sup _ _ i j => exact i.sup j
  | outer _ z => exact same_D z.2 ..
  | inner => exact .D ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ _

end Expr

variable [IsRich Ω] [S.Smooth]

set_option maxHeartbeats 800000 in
theorem tendsto_one {B : Tuple Ω G P Bool} {U : Frame Ω G P} (m : ∀ b, B.frame b ∈ S.frames) (c : R.Countable) (d : Disjoint R B.sites) (u : U ∈ S.frames)
    (du : Disjoint R U.sites) (wu : U.width = (B.frame true).width + (B.frame false).width) {X : I → _} (s : Finset I)
    (h : ∀ i, Expr S R (B.frame · |>.width) (fun _ => ()) .univ (X i)) (q : On R Q) :
    Tendsto (fun α => exc (Q ⊓ B.space) (s.inf (X · B.frame ⊔ (B.frame true).D (B.frame false) α)) / (B.unit * α.area)) G.thin
      (𝓝 (exc (Q ⊓ U.space) (s.inf (X · fun _ => U)) / U.unit)) := by
  classical
  let E := {e : Frame Ω G P × Cell G × Bool // ((e.1 ∈ S.frames ∧ S.Small e.2.1 ∧ S.bound • e.2.1.peak ≤ e.1.width) ∧ e.1.sites ⊆ R) ∧ S.bound • e.2.1.peak ≤ (B.frame e.2.2).width}
  let one (W : Frame Ω G P) : Tuple Ω G P Unit := ⟨fun _ => W, Subsingleton.pairwise⟩
  have off {W} (d : Disjoint R W.sites) : Disjoint R (one W).sites := Set.disjoint_iUnion_right.2 fun _ => d
  have const {Y z} {W : Frame Ω G P} (y : On R Y) (o : On Rᶜ z) (k : Disjoint R W.sites) : exc (Y ⊓ B.space) (Y ⊓ W.space ⊔ z) ≤ exc B.space (W.space ⊔ z) := by
    refine (excess_mono₃ le_rfl (sup_le_sup_left (inf_le_right (a := Y)) _)).trans ?_
    rw [← Indep.inf_sup (by sites [W.on_space]) (by sites)]; simpa only [inf_comm Y] using excess_inf_right_le _ _ Y
  have key {X} (h : Expr S R (B.frame · |>.width) (fun _ => ()) .univ X) : ∃ (n : ℕ) (es : Finset E), ∀ (W : Frame Ω G P) z δ, On Rᶜ z → Disjoint R W.sites →
      exc B.space (W.space ⊔ z) ≤ δ → (∀ e ∈ es, exc (B.space ⊓ (B.frame e.1.2.2).D e.1.1 e.1.2.1) (W.D e.1.1 e.1.2.1 ⊔ z) ≤ δ ∧
        exc (W.D e.1.1 e.1.2.1) ((B.frame e.1.2.2).D e.1.1 e.1.2.1 ⊔ z) ≤ δ) →
      exc (B.space ⊓ X B.frame) (W.space ⊓ X (fun _ => W) ⊔ z) ≤ n * δ ∧ exc (W.space ⊓ X fun _ => W) (X B.frame ⊔ z) ≤ n * δ := by
    induction h with
    | @const Y y => exact ⟨1, ∅, fun W z δ o k l _ => by
        simpa [inf_comm Y, excess_eq_zero₂.2 (le_sup_of_le_left (b := z) (inf_le_right (a := W.space) (b := Y)))] using And.intro ((const y o k).trans l) ((exc_nonneg ..).trans l)⟩
    | inner _ _ n => exact (n rfl).elim
    | @outer b Z ψ _ z s x y =>
      exact ⟨1, {⟨(Z, ψ, b), ⟨⟨z.1, s, y⟩, z.2⟩, x⟩}, fun W z δ _ _ _ h => by simpa using h _ (mem_singleton_self _)⟩
    | sup x y i j =>
      obtain ⟨n, a, i⟩ := i; obtain ⟨n', b, j⟩ := j
      refine ⟨n + n', a ∪ b, fun W z δ o k l h => ?_⟩
      rw [forall_mem_union] at h; replace i := i W z δ o k l h.1; replace j := j W z δ o k l h.2
      have p {X} (h : Expr S R (B.frame · |>.width) (fun _ => ()) .univ X) : Plain (factors (one W)) (X fun _ => W) :=
        (h.subst (fun _ => .inl ()) (w' := fun _ => (B.frame true).width ⊔ (B.frame false).width) (π' := id) (p' := .univ) le_rfl (by simp) (by simp) (by simp)).plain (off k)
      rw [Nat.cast_add, add_mul]
      exact ⟨((Cuts.finsetInf fun i _ => .frame (factors B) i).excess_inf_sup_le (x.plain d) (y.plain d) _).trans
          (add_le_add (i.1.trans' (excess_mono₃ le_rfl (by gcongr; simp))) (j.1.trans' (excess_mono₃ le_rfl (by gcongr; simp)))),
        ((Cuts.frame (factors (one W)) ()).excess_inf_sup_le (p x) (p y) _).trans
          (add_le_add (i.2.trans' (excess_mono₃ le_rfl (by gcongr; simp))) (j.2.trans' (excess_mono₃ le_rfl (by gcongr; simp))))⟩
  choose n es key using fun i => key (h i)
  refine Metric.tendsto_nhds.2 fun η pos => ?_
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt pos (2 + ∑ i ∈ s, (2 * n i + 1 : ℝ))
  have f : S.IsFamily (Option.elim' (B.frame true) fun _ : Unit => B.frame false) := ⟨by simp [Option.forall, m], by
    rintro (_ | _) (_ | _) n <;> first | exact (n rfl).elim | exact B.disjoint (by simp)⟩
  obtain ⟨H, -, room⟩ := exists_rooms (Q := fun _ : Unit => B.sites) c (fun _ => B.countable) Subsingleton.pairwise fun _ => d
  have vol : ∀ᶠ α : Cell G in G.thin, G.vol (U.width + S.bound • α.peak) ≤ G.vol U.width + ε := (Continuous.tendsto' (f := fun x => G.vol (U.width + S.bound • x))
    (by fun_prop) 0 (G.vol U.width) (by simp) |>.comp Cell.tendsto_peak_thin).eventually_le_const (by simpa)
  filter_upwards [vol, Cell.thin_ne_zero, S.thin_fits (m true), S.thin_fits (m false), (tendsto_pi.2 fun _ : Unit => tendsto_id).eventually
    (thin_merge' f c (by rintro (_ | _) <;> exact d.mono_right (B.subset_sites _)) (V := fun e : s.biUnion es => B.frame e.1.1.2.2)
      (fun e => by cases e.1.1.2.2; exacts [⟨some (), rfl⟩, ⟨none, rfl⟩]) (·.1.2) (room ()) (by rintro (_ | _) <;> exact B.subset_sites _) e)] with α vol ne f₁ f₂ ⟨W, sub, k⟩
  have dw := (room ()).off.mono_right sub
  have top : (B.frame true).space ⊓ Stars.spaces (fun _ : Unit => B.frame false) = B.space := by simp [Stars.spaces, Tuple.space]
  have tie : Stars.starRelations (B.frame true) (fun _ : Unit => B.frame false) (fun _ => id α) = (B.frame true).D (B.frame false) α := by simp [Stars.starRelations]
  obtain ⟨mem, width, le, unit, meet, into, onto⟩ := k
  replace unit : W.unit = B.unit * α.area := by simp [unit, Stars.jets, Tuple.unit, mul_assoc]
  replace width : W.width = U.width := by simp [width, wu]
  simp only [top] at le into; simp only [tie] at meet into onto
  have size : exc B.space ((B.frame true).D (B.frame false) α) ≤ rk W.space + ε * W.unit := by
    have := (B.frame true).unit_pos; have := (B.frame false).unit_pos; have := α.area_nonneg
    rw [show B.space = (B.frame true).space ⊓ (B.frame false).space by simp [Tuple.space]]
    grw [S.excess_diagonal_le₃ f₁ f₂ (B.disjoint (by simp)), ← wu, vol]; rw [W.rk_space, width, unit]; exact le_of_eq (by simp [Tuple.unit]; ring)
  have o : On Rᶜ ((B.frame true).D (B.frame false) α) := On.mono (on_D (B.subset_sites _) (B.subset_sites _)) d.subset_compl_left
  have zle : (B.frame true).D (B.frame false) α ≤ B.space := by simp [Tuple.space]
  generalize (B.frame true).D (B.frame false) α = z at *
  have pw := W.unit_pos; have pe := mul_pos e pw
  have span : exc B.space (W.space ⊔ z) ≤ 2 * (ε * W.unit) := by linarith [sup_eq_left.2 le ▸ excess_add_excess₂ B.space W.space z, excess_eq_rank_sub_rank_inf₂ W.space z]
  replace key (i : I) := key i W z _ o dw span
  have k (i) (m : i ∈ s) := key i fun e x => ⟨(into ⟨e, mem_biUnion.2 ⟨i, m, x⟩⟩).trans (by linarith), (onto ⟨e, mem_biUnion.2 ⟨i, m, x⟩⟩).trans (by linarith)⟩
  have copy : exc (Q ⊓ W.space) (s.inf (X · fun _ => W)) / W.unit = exc (Q ⊓ U.space) (s.inf (X · fun _ => U)) / U.unit := by
    simpa [one, Tuple.space, Tuple.unit, comp_def] using excess_pow_div_unit_eq (areCopies c (off du) (off dw) fun _ => ⟨u, mem, width⟩) (.const q)
      (.finsetInf (s := s) fun i _ => (h i).same _ _ fun _ => ())
  have swap {A A' : I → Ω.Sub Unit} (h : ∀ i ∈ s, exc (W.space ⊓ A i) (A' i) ≤ (2 * n i + 1) * (ε * W.unit)) :
      exc (Q ⊓ W.space) (s.inf A') ≤ exc (Q ⊓ W.space) (s.inf A) + (∑ i ∈ s, (2 * n i + 1 : ℝ)) * (ε * W.unit) := by
    grw [excess_le_add_inf₂ inf_le_right (s.inf A) (s.inf A')]; rw [sum_mul, add_le_add_iff_left]
    refine (excess_mono₃ (Finset.le_inf (s := s) (f := fun _ => W.space ⊓ s.inf A) fun _ _ => le_rfl) le_rfl).trans ((GaussianFoundations.exc_finsetInf_le_sum₂ ..).trans (sum_le_sum fun i m => ?_))
    exact (excess_mono₃ (inf_le_inf_left _ (inf_le m)) le_rfl).trans (h i m)
  have a := swap (A := (X · fun _ => W)) (A' := (X · B.frame ⊔ z)) fun i m => (k i m).2.trans (by linarith)
  have b := swap (A' := (X · fun _ => W)) (A := (X · B.frame ⊔ z)) fun i m => by
    have x : exc (W.space ⊓ (X i B.frame ⊔ z)) (W.space ⊓ X i (fun _ => W) ⊔ z) ≤ n i * (2 * (ε * W.unit)) := by
      refine (excess_mono₃ (show _ ≤ B.space ⊓ X i B.frame ⊔ z by rw [inf_sup_assoc_of_le _ zle]; gcongr) le_rfl).trans ((excess_sup_le₂ ..).trans ?_)
      rw [excess_eq_zero₂.2 (le_sup_right (b := z)), add_zero]; exact (k i m).1
    have y : exc (W.space ⊓ (W.space ⊓ X i (fun _ => W) ⊔ z)) (X i fun _ => W) ≤ ε * W.unit := by
      rw [sup_comm, ← inf_sup_assoc_of_le _ inf_le_left]; grw [excess_sup_le₂, excess_eq_zero₂.2 (inf_le_right (b := X i _)), add_zero, excess_le_rk₂, meet]
    linarith [excess_le_add_inf₂ (inf_le_left (a := W.space) (b := X i B.frame ⊔ z)) (W.space ⊓ X i (fun _ => W) ⊔ z) (X i fun _ => W)]
  have lo := excess_mono₃ (inf_le_inf_left Q le) (le_refl (s.inf (X · B.frame ⊔ z)))
  have hi := (excess_triangle₄ _ _ (s.inf (X · B.frame ⊔ z))).trans (add_le_add ((const q o dw).trans span) (excess_sup_le₂ ..))
  rw [excess_eq_zero₂.2 (Finset.le_inf fun _ _ => le_sup_right : z ≤ _)] at hi
  rw [← copy, ← unit, Real.dist_eq, ← sub_div, abs_div, abs_of_pos pw, div_lt_iff₀ pw, abs_sub_lt_iff]
  constructor <;> linarith [mul_lt_mul_of_pos_right small pw]

variable (G) in
def nest [DecidableEq J] : List J → Filter (J → Cell G)
  | [] => pure 0
  | j :: l => G.thin.bind fun α => (nest l).map (update · j α)

omit [IsRich Ω] [S.Smooth] in
theorem tendsto_bind {A B : Type*} {l : Filter A} {m : A → Filter B} {f : B → ℝ} {g r} (a : ∀ᶠ x in l, Tendsto f (m x) (𝓝 (g x))) (b : Tendsto g l (𝓝 r)) :
    Tendsto f (l.bind m) (𝓝 r) := tendsto_nhds.2 fun _ o k => mem_bind'.2 ((a.and (b (o.mem_nhds k))).mono fun _ h => h.1 (o.mem_nhds h.2))

variable [DecidableEq J]

instance (l : List J) : (nest G l).NeBot := by
  induction l with
  | nil => exact pure_neBot
  | cons j l i => exact forall_mem_nonempty_iff_neBot.1 fun _ h => (nonempty_of_mem (mem_bind'.1 h)).elim fun _ h => nonempty_of_mem (Set.mem_ofPred.1 h)

theorem tendsto_nest {l : List J} {i} (m : i ∈ l) : Tendsto (· i) (nest G l) G.thin := by
  induction l with
  | nil => simp at m
  | cons j l h =>
    refine fun s k => mem_bind'.2 ?_
    change ∀ᶠ α in G.thin, ∀ᶠ β : J → Cell G in nest G l, update β j α i ∈ s
    obtain rfl | n := eq_or_ne i j
    exacts [by simpa, .of_forall fun _ => by simpa [n] using (h (by simpa [n] using m)).eventually_mem k]

set_option maxHeartbeats 800000 in
theorem tendsto_merge [Fintype V] [Fintype J] [DecidableEq V] {A : Tuple Ω G P V} {L : Tuple Ω G P J} (base : J → V) (a : ∀ v, A.frame v ∈ S.frames)
    (b : ∀ j, L.frame j ∈ S.frames) (d : Disjoint A.sites L.sites) {l : List J} {s : Finset J} (sub : ∀ j ∈ s, j ∈ l) (c : R.Countable) (oa : Disjoint R A.sites)
    (ol : ∀ j ∈ s, Disjoint R (L.frame j).sites) {U} (u : Fresh S R U fun v => (A.frame v).width + ∑ j ∈ s with base j = v, (L.frame j).width) {X : I → _}
    (t : Finset I) (h : ∀ i, Expr S R (Sum.elim A.frame L.frame · |>.width) (Sum.elim id base) {v | ∀ j, v = .inr j → j ∈ s} (X i)) (q : On R Q) :
    Tendsto (fun α => exc (Q ⊓ s.inf (L.frame · |>.space) ⊓ A.space) (t.inf (X · (Sum.elim A.frame L.frame) ⊔ s.sup fun j => (A.frame (base j)).D (L.frame j) (α j))) /
      A.unit / ∏ j ∈ s, ((L.frame j).unit * (α j).area)) (nest G l) (𝓝 (exc (Q ⊓ U.space) (t.inf (X · (U.frame ∘ Sum.elim id base))) / U.unit)) := by
  induction l generalizing s R U X Q with
  | nil =>
    obtain rfl : s = ∅ := eq_empty_of_forall_notMem (by simpa using sub)
    have := excess_pow_div_unit_eq (areCopies c oa u.off fun v => ⟨a v, ⟨_, u.mem v, .refl _⟩, by simp [u.width]⟩) (.const q) (.finsetInf (s := t) fun i _ => (h i).same _ _ (Sum.elim id base))
    simpa [(h _).congr (A := Sum.elim A.frame L.frame) (B := A.frame ∘ Sum.elim id base) (by simp)] using this.symm
  | cons j l ih =>
  by_cases m : j ∈ s; swap
  · refine tendsto_bind (.of_forall fun α => tendsto_map' ((ih (by grind) c oa ol u h q).congr fun β => ?_)) tendsto_const_nhds
    have e (i) (k : i ∈ s) : update β j α i = β i := update_of_ne (ne_of_mem_of_not_mem k m) ..
    simp only [comp_apply]; rw [prod_congr rfl fun i k => congrArg ((L.frame i).unit * Cell.area ·) (e i k),
      sup_congr rfl fun i k => congrArg ((A.frame (base i)).D (L.frame i)) (e i k)]
  obtain ⟨s, n, rfl⟩ : ∃ t, j ∉ t ∧ insert j t = s := ⟨_, notMem_erase j s, insert_erase m⟩
  rw [forall_mem_insert] at ol
  obtain ⟨B, f⟩ := exists_fresh S ((c.union (L.frame j).countable).union U.countable) (w := fun v => (A.frame v).width + ∑ j ∈ s with base j = v, (L.frame j).width)
    fun v => (Frame.width_pos _).add (sum_nonneg fun _ _ => (Frame.width_pos _).le)
  obtain ⟨⟨o₁, o₂⟩, o₃⟩ := (Set.disjoint_union_left.1 f.off).imp_left Set.disjoint_union_left.1
  let fix : V ⊕ J → (V ⊕ J) ⊕ Frame Ω G P := update .inl (.inr j) (.inr (L.frame j))
  refine tendsto_bind (g := fun α => exc (Q ⊓ (L.frame j).space ⊓ B.space) (t.inf fun i => X i (fun v => (fix v).elim (B.frame ∘ Sum.elim id base) id) ⊔
    (B.frame (base j)).D (L.frame j) α) / B.unit / ((L.frame j).unit * α.area)) ?_ ?_
  · filter_upwards [S.thin_fits (a (base j)), S.thin_fits (b j)] with α x y
    have z (i : I) : Expr S (R ∪ (L.frame j).sites) (Sum.elim A.frame L.frame · |>.width) (Sum.elim id base) {v | ∀ j, v = .inr j → j ∈ s}
        fun T => X i (fun v => (fix v).elim T id) ⊔ (T (.inl (base j))).D (L.frame j) α := by
      refine ((h i).subst fix Set.subset_union_left ?_ ?_ ?_).sup (.outer (by simp) ⟨b j, Set.subset_union_right⟩ (α.about_one ▸ small_about x.small 1) x.wide y.wide)
      · intro v; by_cases e : v = .inr j <;> simp [fix, e]; clear * - e; grind
      · intro v; by_cases e : v = .inr j <;> simp [fix, e, b]
      · intro v u; by_cases e : v = .inr j <;> by_cases k : u = .inr j <;> simp +contextual [fix, e, k]
    have := ih (s := s) (U := B) (by clear * - sub n; grind) (c.union (L.frame j).countable) (oa.union_left (d.symm.mono_left (L.subset_sites j)))
      (fun i k => (ol.2 i k).union_left (L.disjoint (ne_of_mem_of_not_mem k n).symm)) ⟨o₁.union_left o₂, f.mem, f.width⟩ z
      (Class.inf _ (On.inl q) (On.inr (L.frame j).on_space))
    refine tendsto_map' ((this.div_const ((L.frame j).unit * α.area)).congr fun β => ?_)
    have e (i) (k : i ∈ s) : update β j α i = β i := update_of_ne (ne_of_mem_of_not_mem k n) ..
    have k : (fun v => (fix v).elim (Sum.elim A.frame L.frame) id) = Sum.elim A.frame L.frame := funext fun v => by by_cases e : v = .inr j <;> simp [fix, e]
    simp only [comp_apply, k, prod_insert n, sup_insert, inf_insert, update_self, Sum.elim_inl, sup_assoc, inf_assoc]
    rw [prod_congr rfl fun i k => congrArg ((L.frame i).unit * Cell.area ·) (e i k),
      sup_congr rfl fun i k => congrArg ((A.frame (base i)).D (L.frame i)) (e i k), div_div _ (∏ _ ∈ _, _), mul_comm (∏ _ ∈ _, _)]
  let W : Tuple Ω G P V := ⟨update B.frame (base j) (U.frame (base j)), fun v u n => by
    have := fun v => o₃.mono (U.subset_sites (base j)) (B.subset_sites v)
    simp only [update_apply]; split_ifs; exacts [by grind, this _, (this _).symm, B.disjoint n]⟩
  have copy := excess_pow_div_unit_eq (V := W) (areCopies c u.off (Set.disjoint_iUnion_right.2 fun v => by
    simp only [W, update_apply]; split; exacts [u.off.mono_right (U.subset_sites _), o₁.mono_right (B.subset_sites _)]) fun v => by
      refine ⟨u.mem v, ?_⟩; simp only [W, update_apply]; split_ifs with e
      exacts [⟨⟨_, u.mem _, .refl _⟩, by rw [e]⟩, ⟨⟨_, f.mem v, .refl _⟩, by simp [f.width, u.width, filter_insert, Ne.symm e]⟩]) (.const q)
    (.finsetInf (s := t) fun i _ => (h i).same _ _ (Sum.elim id base))
  let T : Tuple Ω G P Bool := ⟨(cond · (B.frame (base j)) (L.frame j)), by
    have := o₂.mono_right (B.subset_sites (base j)); rintro (_ | _) (_ | _) <;> simp [this, this.symm]⟩
  let two (v : V ⊕ J) : Bool ⊕ Frame Ω G P := if v = .inr j then .inl false else if v.elim id base = base j then .inl true else .inr (B.frame (v.elim id base))
  let Z := ⋃ v ≠ base j, (B.frame v).sites
  have z : Z ⊆ B.sites := Set.iUnion₂_subset fun _ _ => B.subset_sites _
  have wide (v : V ⊕ J) (m : ∀ i, v = .inr i → i ∈ insert j s) (n : v ≠ .inr j) : (v.elim A.frame L.frame).width ≤ (B.frame (v.elim id base)).width := by
    rw [f.width]; obtain v | i := v
    · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => (Frame.width_pos _).le)
    · exact le_add_of_nonneg_of_le (Frame.width_pos _).le (single_le_sum (f := (L.frame · |>.width)) (fun _ _ => (Frame.width_pos _).le) (by grind))
  have one := tendsto_one (B := T) (R := R ∪ Z) (by simp [T, b, f.mem]) (c.union (B.countable.mono z)) (Set.disjoint_iUnion_right.2 (Bool.forall_bool.2
    ⟨ol.1.union_left (o₂.symm.mono_left z), (o₁.mono_right (B.subset_sites _)).union_left (Set.disjoint_iUnion₂_left.2 fun _ n => B.disjoint n)⟩)) (u.mem (base j))
    ((u.off.union_left (o₃.symm.mono_left z)).mono_right (U.subset_sites _)) (by simp [T, u.width, f.width, filter_insert, n]; abel) t
    (fun i => (h i).subst two Set.subset_union_left (fun v m b => by simp only [two]; split_ifs with e k <;> rintro ⟨⟩; exacts [by simp [e, T], ⟨trivial, (wide v m e).trans (k ▸ le_rfl)⟩])
      (fun v m b => by simp only [two]; split_ifs with e k <;> rintro ⟨⟩; exact ⟨⟨f.mem _, fun _ x => .inr (Set.mem_biUnion k x)⟩, wide v m e⟩) (by clear * -; grind))
    (Q := Q ⊓ (univ.erase (base j)).inf (B.frame · |>.space))
    (Class.inf _ (On.inl q) (Class.finsetInf _ fun v k => On.mono (Frame.on_space _) fun _ x => .inr (Set.mem_biUnion (ne_of_mem_erase k) x)))
  have space (A : Tuple Ω G P V) : A.space = (univ.erase (base j)).inf (A.frame · |>.space) ⊓ (A.frame (base j)).space := by
    rw [inf_comm, ← inf_insert (f := (A.frame · |>.space)), insert_erase (mem_univ _)]; rfl
  have e (v) (k : v ∈ univ.erase (base j)) : W.frame v = B.frame v := update_of_ne (ne_of_mem_erase k) ..
  simp only [pow_unit] at copy; rw [← copy]
  convert one.div_const (∏ v ∈ univ.erase (base j), (B.frame v).unit) using 2 with α <;> simp only [div_div] <;> 
    refine congrArg₂ _ (congrArg₂ _ ?_ (inf_congr rfl fun i _ => ?_)) ?_
  · rw [space B]; simp [T, Tuple.space]; ac_rfl
  · congr 2; ext1 v; simp only [two, fix, update_apply]; split_ifs <;> simp [T, *]
  · rw [Tuple.unit, ← mul_prod_erase _ _ (mem_univ (base j))]; simp [T, Tuple.unit]; ring
  · rw [space W, inf_assoc, inf_congr rfl fun v k => congrArg Frame.space (e v k)]; simp [W]
  · congr 1; ext1 v; simp only [two]; split_ifs <;> simp [W, *]
  · rw [Tuple.unit, ← mul_prod_erase _ _ (mem_univ (base j)), prod_congr rfl fun v k => congrArg Frame.unit (e v k)]; simp [W]

end SteinbergForms.Cycle.Flat
