import Gln.GaussianModel.SteinbergForms.Descent.Words.FlatApproximation

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset _root_.SteinbergForms.Cycle Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P D β ν : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {k F : S.Ground}
  [Fintype D] [DecidableEq D] [Fintype β] [Fintype ν] [Nonempty ν] {h s : ℕ} {π : LetterRoles (Letter h s)} {v w t : ℝ}
set_option linter.unusedSectionVars false

theorem vol_const (x : ℝ) : G.vol (fun _ => x) = x ^ (2 * G.m) := by simp [DimGroup.vol, ← pow_mul']

theorem path_of_shape {p : List (Stop Ω G P Unit)} {l} (a : HasShape p l) (b : ∀ x ∈ l, x ≤ v) {U} (c : IsPath k w U p) : IsPath k v U p := by
  induction a generalizing U with
  | nil => trivial
  | cons e _ i => rw [List.forall_mem_cons] at b; exact ⟨⟨c.1.1, fun i a => ⟨(c.1.2 i a).1, e i a ▸ b.1⟩, c.1.3, c.1.4⟩, c.2.1, i b.2 c.2.2⟩

set_option maxHeartbeats 1600000 in
theorem exists_cross {e r} {Flat : S.Ground → Prop} (std : π.Standard) (dim : π.d = 2 * G.m) (le : k.GroundFieldLe F) {Y : Bool → β → Sheaf Ω G P Unit} {U O : Bool → Set Site}
    (hY : ∀ b i, ((Y b i).IsOver F ∧ SplitsAt F (Y b i) t) ∧ (Y b i).LiesOn (U b)) {B : Bool → Bridge Ω G P} {u l} (valid : ∀ b, (B b).Valid k u w l ∧ Turns S (B b).path)
    (splits : ∀ {E : Sheaf Ω G P Bool}, E.IsBundle k u → SplitsAt k E t) (ne : l ≠ []) (hi : ∀ x ∈ w :: l, x ≤ v) (t0 : 0 < t) (lo : 2 ⊔ t + h * s * (2 * t) ≤ w)
    {N : ν → Tuple Ω G P Unit} (f : ∀ x i, (N x).frame i ∈ k.frames ∧ ∀ a, ((N x).frame i).width a ∈ Set.Icc 1 v)
    (hO : ∀ b, (O b).Countable ∧ U b ⊆ O b ∧ Disjoint (O b) (B b).sites ∧ ∀ x, Disjoint (O b ∪ (B b).sites) (N x).sites)
    (apart : Disjoint (O false ∪ (B false).sites) (O true ∪ (B true).sites)) {L m C₀}
    (round : ∀ F, Flat F → k.frames ⊆ F.frames → Rounds F v e r L (B · |>.path.tail) N m C₀) {ρ c} {q : Fin (π.d + 1) → Finset D} (root : t ≤ ρ)
    (width : ∀ a, ρ + (h * s + #(q a)) * (2 * t) = w + (a.1 + 1) * (2 * t)) (vol : w ^ (2 * G.m) ≤ c)
    (supply : ∀ᶠ n : ℕ in atTop, letI η : ℝ := 1 / n ^ (2 * (π.d + 1) ^ 2 + 1); ∃ (A : Bool → Star ((Fin h × Fin s) × Fin n ⊕ D) k) (u B ε : ℝ), 0 < u ∧ 0 < ε ∧
      loss ((Fin h × Fin s) × Fin n) h s B (2 * (w + 2 * t) ^ (2 * G.m)) * ε ≤ η ∧ (∀ b, (A b).sites ⊆ O b ∧ Disjoint (U b) (A b).sites ∧
        (((A b).frame none).width = fun _ => ρ) ∧ ∀ j, (((A b).frame (some j)).width = fun _ => 2 * t) ∧ ((A b).frame (some j)).unit = u) ∧
      ∃ᶠ α in G.thin, Nonempty (TwoStarSamples F π Flat A Y U O q u c B ε η (n ^ (π.d + 1)) α)) {ε} (e0 : 0 < ε) :
    letI T (b) (i : β × Fin _) := ((Y b i.1).through (B b).root ((B b).bundle i.2)).along (B b).path
    ∃ χ, Low e r χ ∧ ∀ i j g, |χ i j g - ∑ x, m x * (T false i).pairing (T true j) (N x) id 1 id fun _ => g| ≤ ε := by
  choose valid turn using valid; choose cO sU dO far using hO
  have path (b) := path_of_shape (valid b).widths hi (valid b).path.choose_spec
  choose M p wM shape eq using fun b => List.forall₂_cons_right_iff.1 (valid b).widths
  have st (b) : (B b).sites = (B b).base ∪ (B b).root.sites ∪ ((M b).sites ∪ sitesOf (p b)) := by rw [Bridge.sites, eq]; rfl
  simp only [eq, List.tail_cons, st] at path turn round dO far apart ⊢
  have hs : 0 < h * s := by obtain ⟨j, -⟩ := Finset.mem_map.1 (std.coins ▸ π.j_mem : _ ∈ Cube.coins _ _); exact mul_pos j.1.pos j.2.pos
  have hs' : 2 * t ≤ h * s * (2 * t) := le_mul_of_one_le_left (by positivity) (mod_cast hs)
  have l₁ := le_max_left 2 t; have l₂ := le_max_right 2 t; have w0 : 0 < w := by linarith
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) vol
  obtain ⟨C, low⟩ := thin_low std dim le (E := (B · |>.bundle)) (hY · · |>.1) (fun b i => ⟨((valid b).bundle i).1.isOver, splits ((valid b).bundle i).1, (valid b).rel_le i⟩)
    (turn · _ List.mem_cons_self ()) f round (2 * (w + 2 * t) ^ (2 * G.m)) c q
  let a := (M false).unit * (M true).unit * (c * (B false).root.unit) * (c * (B true).root.unit)
  obtain ⟨n, n1, small, low, A, u, B₁, θ, u0, θ0, loss, hA, supply⟩ := ((eventually_gt_atTop (2 * π.d)).and
    (((tendsto_const_div_atTop_nhds_zero_nat (a * C)).eventually_le_const e0).and (((tendsto_const_nhds (x := (1 : ℝ)).div_atTop
      ((tendsto_pow_atTop (Nat.succ_ne_zero (2 * (π.d + 1) ^ 2))).comp tendsto_natCast_atTop_atTop)).eventually low).and supply))).exists
  have n0 : 0 < n := by omega
  obtain ⟨Z, cZ, sZ, sN⟩ : ∃ Z : Set Site, Z.Countable ∧ (∀ b, O b ∪ ((B b).base ∪ (B b).root.sites ∪ ((M b).sites ∪ sitesOf (p b))) ⊆ Z) ∧ ∀ x, (N x).sites ⊆ Z :=
    ⟨_, (Set.countable_iUnion fun b => (cO b).union (((valid b).countable.union (B b).root.countable).union (countable_sitesOf (M b :: p b)))).union
      (Set.countable_iUnion (N · |>.countable)), fun b _ m => .inl (Set.mem_iUnion_of_mem b m), fun x _ m => .inr (Set.mem_iUnion_of_mem x m)⟩
  obtain ⟨X, fresh, wX, uX⟩ := Family.exists_fresh k (V := Bool × (ℕ ⊕ Option ((Fin h × Fin s) × Fin n ⊕ D))) cZ
    (w := fun x _ => x.2.elim (fun m : ℕ => w + m * (2 * t)) (Option.elim · (w + 2 * t - h * s * (2 * t)) fun _ => 2 * t)) (by rintro ⟨_, _ | _ | _⟩ _ <;> dsimp <;> first | positivity | linarith)
  let T (b) : Star ((Fin h × Fin s) × Fin n ⊕ D) k := X.comap (b, .inr ·) fun _ _ => by simp
  let R (b) : Family ℕ k := X.comap (b, .inl ·) fun _ _ => by simp
  have dis {V W : Type} {e : V → _} {f : W → _} (n : ∀ a b, e a ≠ f b) {i j} : Disjoint (X.comap e i).sites (X.comap f j).sites :=
    Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 fun _ => X.disjoint (n _ _)
  have fT (b) : Disjoint Z (T b).sites := Set.disjoint_iUnion_right.2 fun _ => fresh _
  have fR (b) : Disjoint Z (R b).sites := Set.disjoint_iUnion_right.2 fun _ => fresh _
  have d₁ (a b) : Disjoint (R a).sites (T b).sites := dis (by simp)
  have d₂ : Disjoint (R false).sites (R true).sites := dis (by simp)
  have d₃ : Disjoint (T false).sites (T true).sites := dis (by simp)
  have wR (b) (m : ℕ) : (if m = 0 then (B b).root else (R b).frame m).width = fun _ => w + m * (2 * t) := by split; exacts [by ext; simp [(valid b).root, ‹m = 0›], wX _]
  let W (b) : Ribs ((Fin h × Fin s) × Fin n) D k t := ⟨A b, T b, fun m => if m = 0 then (B b).root else (R b).frame m, U b, (B b).base, (B b).root.sites ∪ (R b).sites, u,
    ((T false).frame (some (.inl (⟨⟨0, Nat.pos_of_mul_pos_right hs⟩, 0, Nat.pos_of_mul_pos_left hs⟩, ⟨0, n0⟩)))).unit, (valid b).countable, ⟨u0, Frame.unit_pos _⟩,
    fun _ => ⟨(hA b).2.2.1 ▸ root, le_of_le_of_eq (by dsimp; linarith) (congrFun (wX (b, .inr none)) _).symm⟩, fun j => ⟨((hA b).2.2.2 j).1, wX _, ((hA b).2.2.2 j).2, uX _ _ rfl⟩,
    fun m => ⟨by split; exacts [(valid b).root.1, Family.mem ..], by split; exacts [Set.subset_union_left, ((R b).frame_subset m).trans Set.subset_union_right],
      fun _ => wR b m ▸ le_add_of_le_of_nonneg (by linarith) (by positivity)⟩,
    (hA b).2.1, by and_intros <;> sites [(hA b).1, sU b, dO b, sZ b, fT b, fR b, d₁ b b, (valid b).root.2.1]⟩
  obtain ⟨α, ⟨z⟩, H⟩ := (supply.and_eventually (eventually_all.2 fun pick => low (by dsimp; positivity) W O
    (fun b => O b ∪ (B b).base ∪ ((B b).root.sites ∪ (R b).sites) ∪ (T b).sites ∪ (M b).sites) pick (u := u) (n := n ^ (π.d + 1)) (by simp; nlinarith) θ0
    (one_le_pow₀ (mod_cast n0)) loss (fun b => ⟨rfl, rfl, (hY b · |>.2), ((valid b).bundle · |>.2), fun a x m e => (wR b m).trans (by
      replace e := congr(($e : ℝ)); push_cast at e
      ext; simp [W, Family.width, hA b]; linear_combination -width a - 2 * t * e), by rwa [wR, vol_const, Nat.cast_zero, zero_mul, add_zero], fun x => by
        have : (#x : ℝ) ≤ h * s := mod_cast (card_le_univ x).trans_eq (by simp)
        rw [show Family.width _ x = fun _ => w + 2 * t - h * s * (2 * t) + #x * (2 * t) by ext; simp [W, T, Family.width, Family.comap, wX], vol_const]
        gcongr 2; exacts [add_nonneg (by linarith) (by positivity), by nlinarith], fun x e => by
        replace e := congr(($e : ℝ)); push_cast at e
        ext; simp [W, T, Family.width, Family.comap, wX, wM]; linear_combination -2 * t * e,
      ⟨(path b).1, fun _ => Family.mem .., fun _ a => by
        rw [show (Tuple.frame _ _).width a = w + 2 * t - h * s * (2 * t) from congrFun (wX (b, .inr none)) a]
        constructor <;> linarith [hi w List.mem_cons_self], (path b).1.3, (path b).1.4⟩,
      ⟨fun e => ne (List.forall₂_nil_left_iff.1 (e ▸ shape b)), (path b).2.2.off (by sites [(path b).2.2.disjoint, dO b, sZ b, fT b, fR b])⟩,
      ((cZ.union (R b).countable_sites).union (T b).countable_sites).mono (by sites [sZ b]), fun x => by sites [far b x, sN x, fT b, fR b], sU b, .rfl,
      by dsimp only [W]; sites [dO b, sZ b, fT b], by dsimp only [W]; sites [dO b, sZ b, fR b, (path b).2.1]⟩)
    (by sites [sZ false, sZ true, fT false, fT true, fR false, fR true, d₁ false true, d₁ true false]))).exists
  obtain ⟨χ, low, near⟩ := H _ z rfl
  have := (M false).unit_pos; have := (M true).unit_pos; have := (B false).root.unit_pos; have := (B true).root.unit_pos
  refine ⟨_, low.comb (I := Unit) (I' := Unit) (fun _ _ => a * (((n : ℝ) ^ (π.d + 1)) ^ (π.d + 1)) ^ 2) 1 (fun i _ => i) fun i _ => i, fun i j g => le_trans ?_ small⟩
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left (near i j g) (abs_nonneg (a * (((n : ℝ) ^ (π.d + 1)) ^ (π.d + 1)) ^ 2))).trans_eq ?_)
  · rw [← abs_mul, mul_sub]; congr 2; simp; simp only [W, ite_true, a]; field_simp
  rw [abs_of_pos (by positivity)]; dsimp; field_simp; ring

end SteinbergForms.ModuleWords
