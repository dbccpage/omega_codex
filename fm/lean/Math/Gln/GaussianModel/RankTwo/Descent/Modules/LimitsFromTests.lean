import Gln.GaussianModel.RankTwo.Descent.Modules.Defs

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv
variable {I : Type} {l : Filter I} {L : I → Lin} [∀ i, Sited (L i)] {ι κ : Type} [Finite ι] [Finite κ]

class Summands (L : Lin) [Sited L] : Prop where
  out {Y Z : L.Sub Unit} {ε : ℝ} : ε ∈ Set.Ioo 0 1 → rk Y + rk Z ≤ 1 + ε → exc ⊤ (Y ⊔ Z) ≤ ε ^ 2 → ∃ Q, Flat Q ∧ dist Q Y ≤ 4 * ε

instance {L : Lin} [Tensor L] : Summands L := ⟨fun {Y _ _} e _ _ => ⟨Y, flat_of_tensor _, by simp [e.1.le]⟩⟩

section
variable {k F : Lin} [Sited k] [Sited F]

variable (l L k) in
structure Meets where
  Rep {ι : Type} [Finite ι] : k.Sub ι → (∀ i, (L i).Sub ι) → Prop
  bot {ι : Type} [Finite ι] : Rep (⊥ : k.Sub ι) fun _ => ⊥
  inf {ι : Type} [Finite ι] {X Y : k.Sub ι} {x y} : Rep X x → Rep Y y → Rep (X ⊓ Y) fun i => x i ⊓ y i
  comap {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) {X x} : Rep X x → Rep (X.comap m) fun i => (x i).comap m
  perm {ι : Type} [Finite ι] (g) {X : k.Sub ι} {x} : Rep X x → Rep (perm g X) fun i => perm g (x i)
  rk {ι : Type} [Finite ι] {X : k.Sub ι} {x} : Rep X x → Tendsto (fun i => rk (x i)) l (𝓝 (rk X))

private theorem map_inf_map {L : Lin} {α β : Type} [Finite α] [Finite β] (m : Mat α ι) (n : Mat β ι) (X : L.Sub α) (Y) :
    X.map m ⊓ map n Y = (X.comap .fst ⊓ Y.comap .snd ⊓ ker (m.comp .fst - n.comp .snd)).map (m.comp .fst) := by
  ext; simp [Sum.exists_sum, sub_eq_zero]; grind

private theorem comap_map' {L : Lin} {α : Type} [Finite α] (m : Mat α κ) (n : Mat ι κ) (X : L.Sub α) :
    (X.map m).comap n = (X.comap .fst ⊓ ker (m.comp .fst - n.comp .snd)).map .snd := by
  ext; simp [Sum.exists_sum, sub_eq_zero]

def Meets.images (V : Meets l L k) : Prelimit l L k where
  Rep {ι} _ X x := ∃ (α : Type) (_ : Finite α) (m : Mat α ι) (Y y : _), V.Rep Y y ∧ X = Y.map m ∧ x = fun i => (y i).map m
  top {ι} _ := ⟨_, inferInstance, 1, _, _, V.comap (0 : Mat ι ι) V.bot, by ext; simp, by ext; simp⟩
  inf := by
    rintro ι _ _ _ _ _ ⟨α, _, m, X, x, h, rfl, rfl⟩ ⟨β, _, n, Y, y, h', rfl, rfl⟩
    exact ⟨_, inferInstance, _, _, _, V.inf (V.inf (V.comap _ h) (V.comap _ h')) (V.comap _ V.bot), map_inf_map .., funext fun _ => map_inf_map ..⟩
  map := by rintro ι κ _ _ n _ _ ⟨α, _, m, X, x, h, rfl, rfl⟩; exact ⟨_, ‹_›, _, _, _, h, Lin.Sub.map_map .., funext fun _ => Lin.Sub.map_map ..⟩
  comap := by
    rintro ι κ _ _ n _ _ ⟨α, _, m, X, x, h, rfl, rfl⟩
    exact ⟨_, inferInstance, _, _, _, V.inf (V.comap _ h) (V.comap _ V.bot), comap_map' .., funext fun _ => comap_map' ..⟩
  perm := by rintro ι _ g _ _ ⟨α, _, m, X, x, h, rfl, rfl⟩; exact ⟨_, ‹_›, m, _, _, V.perm g h, by simp⟩
  rk := by
    rintro ι _ _ _ ⟨α, _, m, X, x, h, rfl, rfl⟩
    simpa only [eq_sub_of_add_eq' (rk_exact m _)] using (V.rk h).sub (V.rk (V.inf h (V.comap m V.bot)))

theorem Meets.rep_images (V : Meets l L k) {X : k.Sub ι} {x} (h : V.Rep X x) : V.images.Rep X x := ⟨_, ‹_›, 1, _, _, h, by simp⟩

namespace Prelimit
variable (V : Prelimit l L k)

def Near (X : k.Sub ι) (x : ∀ i, (L i).Sub ι) : Prop := ∀ ε > 0, ∃ Y y, V.Rep Y y ∧ Dist.dist X Y ≤ ε ∧ ∀ᶠ i in l, Dist.dist (x i) (y i) ≤ ε

def closure : Prelimit l L k where
  Rep := V.Near
  top _ e := ⟨_, _, V.top, by simp [e.le]⟩
  inf h h' ε e :=
    let ⟨_, _, r, d, t⟩ := h _ (half_pos e); let ⟨_, _, r', d', t'⟩ := h' _ (half_pos e)
    ⟨_, _, V.inf r r', by grw [dist_inf_inf, d, d', add_halves], (t.and t').mono fun _ d => by grw [dist_inf_inf, d.1, d.2, add_halves]⟩
  map m _ _ h ε e := let ⟨_, _, r, d, t⟩ := h ε e; ⟨_, _, V.map m r, (dist_map_le ..).trans d, t.mono fun _ => (dist_map_le ..).trans⟩
  comap m _ _ h ε e := let ⟨_, _, r, d, t⟩ := h ε e; ⟨_, _, V.comap m r, (dist_comap_le ..).trans d, t.mono fun _ => (dist_comap_le ..).trans⟩
  perm g _ _ h ε e := let ⟨_, _, r, d⟩ := h ε e; ⟨_, _, V.perm g r, by simpa using d⟩
  rk {_ _ X x} h := Metric.tendsto_nhds.2 fun ε e => by
    obtain ⟨Y, y, r, d, t⟩ := h (ε / 3) (by simpa)
    filter_upwards [t, Metric.tendsto_nhds.1 (V.rk r) (ε / 3) (by simpa)] with i a b
    have := abs_rk_sub_le X Y; have := abs_rk_sub_le (x i) (y i)
    rw [Real.dist_eq] at *; grind

theorem Near.congr {V : Prelimit l L k} {X : k.Sub ι} {x y} (h : V.Near X x) (t : ∀ ε > 0, ∀ᶠ i in l, Dist.dist (x i) (y i) ≤ ε) : V.Near X y := fun _ e =>
  let ⟨_, _, r, d, u⟩ := h _ (half_pos e)
  ⟨_, _, r, by linarith, (u.and (t _ (half_pos e))).mono fun i d => by grw [dist_triangle_left _ _ (x i), d.1, d.2, add_halves]⟩

theorem exists_limit [Unbounded l] [∀ i, Summands (L i)] (compl : ∀ X : k.Sub Unit, ∃ Y, IsCompl X Y)
    (dense : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), ∀ ε > 0, ∃ Y y, HasLim y ∧ V.Rep Y y ∧ Dist.dist X Y ≤ ε) :
    ∃ W : Limit l L k, ∀ {ι : Type} [Finite ι] {X : k.Sub ι} {x}, W.Rep X x ↔ V.Near X x := by
  have all {ι : Type} [Finite ι] (X : k.Sub ι) : ∃ x, HasLim x ∧ V.Near X x := by
    choose Y y lim r d using fun n : ℕ => dense X (1 / (n + 1)) (by positivity)
    obtain ⟨n, t, p⟩ := exists_slow (l := l) fun n => (eventually_all_finset (Finset.Iic n)).2 fun m _ =>
      (V.dist (r n) (r m)).eventually_le_const (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := m)))
    choose S c o using fun n => HasLim.exists_on (y n) (h := lim n)
    refine ⟨fun i => y (n i) i, .of_on (Set.countable_iUnion c) fun i => On.mono (o _ i) (Set.subset_iUnion S _), fun ε e => ?_⟩
    obtain ⟨m, lt⟩ := exists_nat_one_div_lt (ε := ε / 3) (by simpa)
    refine ⟨_, _, r m, by linarith [d m], ?_⟩
    filter_upwards [p, t.eventually_ge_atTop m] with i p le
    grw [p _ le_rfl m (by simpa), dist_triangle_left _ _ X, d, d, ← le]; linarith
  refine ⟨⟨V.closure, fun h t => Near.congr h fun _ => t.eventually_le_const, all, fun X => ?_⟩, .rfl⟩
  obtain ⟨Y, i⟩ := compl X
  obtain ⟨⟨x, _, r⟩, y, -, r'⟩ := And.intro (all X) (all Y)
  have (i : I) : Nonempty {Q : (L i).Sub Unit // Flat Q} := ⟨⊤, fun _ _ _ _ => by simp⟩
  obtain ⟨q, d⟩ := exists_diagonal_pos (l := l) (p := fun ε i (Q : {Q : (L i).Sub Unit // Flat Q}) => Dist.dist Q.1 (x i) ≤ ε) (fun ε e => by
    obtain ⟨δ, p, lt⟩ := exists_between (lt_min one_pos (div_pos e four_pos))
    rw [lt_min_iff] at lt
    filter_upwards [((V.closure.rk r).add (V.closure.rk r')).eventually_le_const (u := 1 + δ) (by simpa [rk_add_of_isCompl i]),
      (V.closure.exc V.closure.top (V.closure.sup r r')).eventually_le_const (u := δ ^ 2) (by simp [i.sup_eq_top, p])] with i a b
    obtain ⟨Q, q, d⟩ := Summands.out ⟨p, lt.1⟩ a b
    exact ⟨⟨Q, q⟩, by linarith⟩) fun _ a b => b.trans a
  obtain ⟨S, c, o⟩ := HasLim.exists_on x
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ c
  have (i : I) : ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ On (S ∪ .range u) (GaussianFoundations.perm g (q i).1) := by
    classical
    obtain ⟨T, t, d, o⟩ := exists_on_union S (q i).1
    obtain ⟨n, j⟩ := Set.countable_iff_exists_injOn.1 t
    obtain ⟨g, e⟩ := Site.exists_extend (c.union t) (f := fun s => if s ∈ S then s else u (n s)) (by intro a _ b _; have := @inj (n a) (n b); have := @j a; grind)
    exact ⟨g, by grind, On.mono (On.image o g) (by grind)⟩
  choose g e o' using this
  refine ⟨_, .of_on (c.union (Set.countable_range u)) o', Near.congr r fun ε p => (d ε p).mono fun i h => ?_, fun i => (q i).2.perm _⟩
  rwa [← On.fixed (o i) (e i), Emb.dist_eq, dist_comm]

theorem near {X : k.Sub ι} {x} (h : V.Rep X x) : V.Near X x := fun _ e => ⟨_, _, h, by simp [e.le]⟩

theorem exists_adjoin {G : Type} (j : SitedFieldEmbedding k F) (A : G → F.Sub Unit) (a : ∀ i, G → (L i).Sub Unit)
    (h : ∀ ⦃α : Type⦄ [Finite α] (p : α → Perm Site) (g) {C c}, V.Rep C c → Tendsto (fun i => GaussianFoundations.rk (blockOf (a i) p g ⊓ c i)) l (𝓝 (GaussianFoundations.rk (blockOf A p g ⊓ j C)))) :
    ∃ W : Prelimit l L F, (∀ g, W.Rep (A g) (a · g)) ∧ ∀ {ι : Type} [Finite ι] {C : k.Sub ι} {c}, V.Rep C c → W.Rep (j C) c := by
  let R {ι : Type} [Finite ι] (X : F.Sub ι) (x : ∀ i, (L i).Sub ι) := ∃ (α : Type) (_ : Finite α) (p : α → Perm Site) (g : α → G) (m : Mat ι (Σ _ : α, Unit))
    (C c : _), V.Rep C c ∧ X = (blockOf A p g).comap m ⊓ j C ∧ x = fun i => (blockOf (a i) p g).comap m ⊓ c i
  have const {ι : Type} [Finite ι] {C : k.Sub ι} {c} (r : V.Rep C c) : R (j C) c := ⟨Empty, inferInstance, 1, Empty.elim, 0, C, c, r, by ext; simp, by ext; simp⟩
  let W : Meets l L F := by
    refine ⟨R, fun {ι} _ => by simpa using const (V.bot (ι := ι)), ?_, ?_, ?_, ?_⟩
    · rintro ι _ _ _ _ _ ⟨α, _, p, g, m, C, c, r, rfl, rfl⟩ ⟨β, _, p', g', m', C', c', r', rfl, rfl⟩
      let n : Mat ι (Σ _ : α ⊕ β, Unit) := (Mat.pull fun x => x.1.map (⟨·, ()⟩) (⟨·, ()⟩)).comp (m.pair m')
      exact ⟨α ⊕ β, inferInstance, Sum.elim p p', Sum.elim g g', n, _, _, V.inf r r', by ext; simp [n, and_and_and_comm], by ext; simp [n, and_and_and_comm]⟩
    · rintro ι κ _ _ n _ _ ⟨α, _, p, g, m, C, c, r, rfl, rfl⟩
      exact ⟨α, ‹_›, p, g, m.comp n, _, _, V.comap n r, by ext; simp, by ext; simp⟩
    · rintro ι _ q _ _ ⟨α, _, p, g, m, C, c, r, rfl, rfl⟩
      exact ⟨α, ‹_›, (q * p ·), g, m, _, _, V.perm q r, by simp [blockOf, perm_mul]⟩
    · rintro ι _ _ _ ⟨α, _, p, g, m, C, c, r, rfl, rfl⟩
      have e {L : Lin} [Sited L] (B) (C : L.Sub ι) : GaussianFoundations.rk (Lin.Sub.comap m B ⊓ C) = GaussianFoundations.rk (C ⊓ ker m) + GaussianFoundations.rk (B ⊓ C.map m) := by
        rw [← rk_exact m, inf_comm _ C, map_inf_comap, inf_comm B, inf_assoc, inf_of_le_right (comap_mono m bot_le)]
      simp only [e]
      refine .add ?_ (by simpa using h p g (V.map m r))
      simpa [← j.rk_eq (C ⊓ _)] using V.rk (V.inf r (V.comap m V.bot))
  exact ⟨W.images, fun g => W.rep_images ⟨Unit, inferInstance, 1, fun _ => g, .pull fun _ => (), _, _, V.top, by ext; simp, by ext; simp⟩,
    fun r => W.rep_images (const r)⟩

def comp {J : Type} {l' : Filter J} {e : J → I} (t : Tendsto e l' l) : Prelimit l' (fun j => L (e j)) k where
  Rep X y := ∃ x, V.Rep X x ∧ y = fun j => x (e j)
  top := ⟨_, V.top, rfl⟩
  inf := by rintro ι _ _ _ _ _ ⟨_, r, rfl⟩ ⟨_, r', rfl⟩; exact ⟨_, V.inf r r', rfl⟩
  map := by rintro ι κ _ _ m _ _ ⟨_, r, rfl⟩; exact ⟨_, V.map m r, rfl⟩
  comap := by rintro ι κ _ _ m _ _ ⟨_, r, rfl⟩; exact ⟨_, V.comap m r, rfl⟩
  perm := by rintro ι _ g _ _ ⟨_, r, rfl⟩; exact ⟨_, V.perm g r, rfl⟩
  rk := by rintro ι _ _ _ ⟨_, r, rfl⟩; exact (V.rk r).comp t

def restrict (σ : SitedFieldEmbedding F k) : Prelimit l L F where
  Rep X := V.Rep (σ X)
  top := by simpa using @V.top
  inf h h' := by simpa using V.inf h h'
  map m _ _ h := by simpa using V.map m h
  comap m _ _ h := by simpa using V.comap m h
  perm g _ _ h := by simpa using V.perm g h
  rk h := by simpa using V.rk h

end Prelimit
end

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin k) {P : I → Type} {w : ∀ i, Weight (P i)}

theorem exists_stages [Unbounded l] [∀ i, Summands (L i)] (V : Limit l L k) (v : ∀ x : Σ i, P i, Member → (L x.1).Sub Unit) [∀ m, HasLim (v · m)]
    (h : ∀ ⦃α : Type⦄ [Finite α] (p : α → Perm Site) (g C), ∃ c, V.Rep C c ∧ Tendsto (fun x => rk (blockOf (v x) p g ⊓ c x.1)) (inMean l w)
      (𝓝 (rk (blockOf (fun m => Fun.map f (S.toFun (S.member m))) p g ⊓ Fun.const k C)))) :
    ∃ 𝒮 : Stages S f l L w, 𝒮.const = V ∧ 𝒮.Generic ∧ ∀ m, 𝒮.value.Rep (S.member m) (v · m) := by
  obtain ⟨W, mem, const⟩ := (V.comp (tendsto_fst_inMean (w := w))).exists_adjoin (Fun.const k) (fun m => Fun.map f (S.toFun (S.member m))) v (by
    rintro α _ p g C _ ⟨c, r, rfl⟩
    obtain ⟨c', r', t⟩ := h p g C
    exact t.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun x => (abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans (by simp)))
      (dist_self C ▸ (V.dist r' r).comp tendsto_fst_inMean)))
  let W' := W.restrict ((Fun.map f).comp S.toFun)
  have base {ι : Type} [Finite ι] {C : S.const.lin.Sub ι} {c} (r : V.Rep (f C) c) : W'.Rep (S.const.incl C) fun x => c x.1 := by
    change W.Rep _ _
    simpa using const ⟨c, r, rfl⟩
  obtain ⟨U, e⟩ := W'.exists_limit (fun X => (S.rich.exists_isCompl (le_baseConstants_of_swaps S.swaps trivial)).imp fun _ => And.right) fun X ε e => by
    obtain ⟨Y, y, d⟩ := S.exists_formula X e
    let C : Class Ω := ⟨fun Y => ∃ y, HasLim y ∧ W'.Rep Y y, ⟨_, inferInstance, W'.top⟩, fun ⟨_, _, r⟩ ⟨_, _, r'⟩ => ⟨_, inferInstance, W'.inf r r'⟩,
      fun ⟨_, _, r⟩ => ⟨_, inferInstance, W'.map _ r⟩, fun ⟨_, _, r⟩ => ⟨_, inferInstance, W'.comap _ r⟩⟩
    refine (S.formula_le (P := C) (fun _ _ X x => ?_) (fun g m => ⟨_, HasLim.perm g, W'.perm g (mem m)⟩) y).elim fun y h => ⟨Y, y, h.1, h.2, d.le⟩
    obtain ⟨X, rfl⟩ := S.const.exists_incl x
    obtain ⟨c, _, r⟩ := V.exists_rep (f X)
    exact ⟨_, HasLim.comp c _, base r⟩
  refine ⟨⟨V, U, fun r => e.2 (W'.near (base r))⟩, rfl, fun r r' => W.closure.exc (W.near (const ⟨_, r, rfl⟩)) fun ε p => ?_, fun m => e.2 (W'.near (mem m))⟩
  obtain ⟨Y, y, r, d, t⟩ := e.1 r' ε p
  exact ⟨_, y, r, (((Fun.map f).comp S.toFun).dist_eq ..).trans_le d, t⟩

end RankTwoForms.Descent
