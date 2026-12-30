import Gln.GaussianModel.SteinbergForms.Crossing.Depth.GradedSubquotients
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.Smith
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.CentralCoordinates

noncomputable section
namespace SteinbergForms.Lifting
open GaussianFoundations CategoryTheory Limits Degrees Filter Topology RankTwoForms Finset
open RamanujanBound hiding len len_nonneg len_add
open ValuedField

section
variable {B J Λ : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {C : Λ → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)] [∀ j, SemiLength (C j)]
  {D : Type*} [Category* D] [Abelian D] [SemiLength D] {l : Filter Λ} {c : Λ → ℝ}

def Degrees.Mod.Tends (N : ∀ j, A.Mod (C j)) (c : Λ → ℝ) (l : Filter Λ) (M : A.Mod D) : Prop := ∀ m, Tendsto (fun j => (N j).ranks m / c j) l (𝓝 (M.ranks m))

namespace Degrees.Mod.Tends
variable {N : ∀ j, A.Mod (C j)} {M : A.Mod D}

theorem len (h : Tends N c l M) (a) : Tendsto (fun j => RamanujanBound.len ((N j).obj a) / c j) l (𝓝 (RamanujanBound.len (M.obj a))) := by
  convert h ⟨fun _ : Unit => a, fun _ : Unit => a, fun _ _ => 1, fun _ _ => A.one_mem a⟩ <;>
    exact .trans (by simp) (congrArg rank (a₁ := 𝟙 (⨁ fun _ : Unit => _)) (by ext ⟨⟩ ⟨⟩; simp))

theorem homology (h : Tends N c l M) {n a} {x : Fin n → B} (k : A.IsChain a x) : Tendsto (fun j => (N j).homology a x / c j) l (𝓝 (M.homology a x)) := by
  let s (I K : Finset (Fin n)) (i : K) := if K.erase i = I then (-1 : ℤ) ^ #(K.filter (· < i.1)) • x i else 0
  have m (I K i) : s I K i ∈ A.hom (a #I) (a #K) := by dsimp only [s]; split_ifs with e; exacts [zsmul_mem (e ▸ k.erase i.2) _, zero_mem _]
  simp only [Mod.homology, sub_div, sum_div, mul_div_assoc]
  refine (tendsto_finsetSum _ fun _ _ => h.len _).sub (.const_mul _ ?_)
  convert h ⟨fun I => a #I, fun K => a #K, fun I K => ∑ i, s I K i, fun I K => sum_mem fun i _ => m I K i⟩
  all_goals
    refine congrArg (fun m => rank (biproduct.matrix m)) (funext₂ fun I K => ?_)
    rw [act_sum _ _ (m I K), ← sum_coe_sort]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [s]; split_ifs with e
    · subst e; obtain h | h := neg_one_pow_eq_or ℤ #(K.filter (· < i.1)) <;> simp [h, act_neg _ (k.erase i.2)]
    · simp

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} {A : Nets κ n} {N : ∀ j, A.Mod (C j)} {M : A.Mod D}

theorem size (h : Tends N c l M) (W) : Tendsto (fun j => A.size W (N j) / c j) l (𝓝 (A.size W M)) := by
  simp only [Nets.size, sum_div]; exact tendsto_finsetSum _ fun _ _ => h.len _

theorem defect (h : Tends N c l M) (W) : Tendsto (fun j => A.defect W (N j) / c j) l (𝓝 (A.defect W M)) := by
  simp only [Nets.defect, sum_div]; exact tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => h.homology (A.isChain ..)

end Degrees.Mod.Tends
end

variable {K : Lin} [Tensor K] [ValuedField K] {θ t : ℝ}

theorem tendsto_len_twist {ι : Type} [Finite ι] {M X : K.Mod ι} (l : M ≤ X) (w : X ≲ ball 0) : Tendsto (fun θ => len M (twist θ X) / θ) atTop (𝓝 (rk (ValuedField.span M))) := by
  obtain ⟨s, p, b⟩ := w.exists_pos
  have up : ∀ᶠ θ in atTop, len M (twist θ X) / θ ≤ rk (ValuedField.span M) :=
    (eventually_gt_atTop 0).mono fun θ p => (div_le_iff₀' p).2 (len_le_mul_rk p.le (twist_le_twist le_rfl l))
  refine tendsto_order.2 ⟨fun r lt => ?_, fun r lt => up.mono fun _ h => h.trans_lt lt⟩
  obtain ⟨u, lt, pos⟩ := (((tendsto_lead_atTop M).eventually_const_lt lt).and (eventually_ge_atTop 0)).exists
  obtain ⟨V, le, e⟩ := exists_lat_le (twist (-u) M)
  rw [lead, ← e, red.rk_eq] at lt
  filter_upwards [eventually_gt_atTop (s + u), (((tendsto_const_nhds (x := (s + u) * rk V)).div_atTop tendsto_id).const_sub (rk V)).eventually_const_lt
    (u := r) (by simpa)] with θ big h
  have pθ : 0 < θ := by linarith
  refine h.trans_le ((le_div_iff₀ pθ).2 ?_)
  calc _ = (θ - s - u) * rk V := by dsimp; field_simp; ring
    _ = len (lat V) (ball (θ - s - u)) := (len_lat_ball _ (by linarith)).symm
    _ ≤ len (twist (-u) M) (twist (-u) (twist θ X)) := len_mono le (by simpa [twist_twist, show θ - s - u + s = -u + θ by ring] using twist_le_twist (le_refl (θ - s - u)) b)
    _ = _ := len_twist ..

theorem hom_sigma {L L' : Lin} (φ : GaussianFoundations.Hom L L') {α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) :
    φ (.sigma X) = .sigma fun a => φ (X a) := by simp [Lin.Sub.sigma]

theorem abs_limsup_sub_le {g : ℝ → ℝ} {f d c : ℝ} (p : 0 < θ) (d0 : 0 ≤ d) (h : ∀ (k : ℕ), ∀ t ∈ Set.Icc 0 θ, |g (t + k * θ) - k * f| ≤ k * d + c) :
    |limsup (fun Θ => g Θ / Θ) atTop - f / θ| ≤ d / θ := by
  have key (Θ) (q : 0 < Θ) : |g Θ / Θ - f / θ| ≤ d / θ + (c + |f|) / Θ := by
    obtain ⟨k, lo, hi⟩ : ∃ k : ℕ, k ≤ Θ / θ ∧ Θ / θ < k + 1 := ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
    have a := h k (Θ - k * θ) ⟨by linarith [(le_div_iff₀ p).1 lo], by linarith [(div_lt_iff₀ p).1 hi]⟩
    have c₁ : |(k - Θ / θ) * f| ≤ |f| := (abs_mul ..).trans_le (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩))
    have c₂ : k * d ≤ Θ / θ * d := by gcongr
    have : |g Θ - Θ / θ * f| ≤ Θ / θ * d + (c + |f|) := by rw [sub_add_cancel] at a; rw [abs_le] at a c₁ ⊢; constructor <;> linarith
    convert div_le_div_of_nonneg_right this q.le using 1
    · rw [← abs_of_pos q, ← abs_div, abs_of_pos q]; congr 1; field_simp
    · field_simp
  refine le_of_forall_pos_le_add fun ε e => ?_
  have ev : ∀ᶠ Θ in atTop, |g Θ / Θ - f / θ| ≤ d / θ + ε := by
    filter_upwards [eventually_gt_atTop 0, ((tendsto_const_nhds (x := c + |f|)).div_atTop tendsto_id).eventually_le_const e] with Θ q l
    exact (key Θ q).trans (add_le_add le_rfl l)
  simp only [abs_sub_le_iff, sub_le_comm (a := f / θ), eventually_and] at ev ⊢
  have up := ev.1.mono fun _ => sub_le_iff_le_add.1
  exact ⟨sub_le_iff_le_add.2 (limsup_le_of_le (.of_frequently_ge ev.2.frequently) up), le_limsup_of_frequently_le ev.2.frequently ⟨_, up⟩⟩

theorem exists_reduce (q : ℚ →+* Field.IntegralOperators K) (p : 0 < θ) : ∃ (D : LenCat ℚ) (Y : D) (f : Field.IntegralOperators K →+* End Y), ∀ {α β : Type} [Fintype α] [Fintype β]
    (a : α → β → Field.IntegralOperators K), rank (biproduct.matrix fun i j => f (a i j)) = len ((blockMap fun i j => Field.IntegralOperators.val (a i j)).act (ball 0)) (ball θ) := by
  let _ := q.toAlgebra' fun r x => by
    have u := (Nat.cast_ne_zero (R := ℚ).2 r.den_ne_zero).isUnit.map q
    refine u.mul_right_cancel ?_
    rw [mul_assoc x, ← map_mul, r.mul_den_eq_num, mul_assoc, map_natCast, ← Nat.cast_comm, ← mul_assoc, ← map_natCast q, ← map_mul, r.mul_den_eq_num,
      map_intCast, Int.cast_comm]
  let A : Degrees (Field.IntegralOperators K) Unit := ⟨⊤, fun _ => trivial, fun _ _ => trivial⟩
  let R : Rep K A fun _ => Unit := ⟨fun _ _ => Field.IntegralOperators.val, fun _ _ => map_add .., fun _ _ => map_mul ..⟩
  have s (t) : (R.map sub).Stable fun _ => ball t := Rep.stable_iff.2 ⟨fun _ _ a _ => by
    simpa only [← act_twist, twist_ball, add_zero, Field.IntegralOperators.lattice] using! twist_le_twist (le_refl t) a.lattice_le, fun _ _ _ => by simp [R]⟩
  let P : (R.map sub).Pair := ⟨_, _, s 0, s θ, fun _ => ball_le_ball p.le, fun _ => ball_within_ball ..⟩
  obtain ⟨D, M, e⟩ := P.mod.exists_copy
  refine ⟨D, M.obj (), .mk' ⟨⟨M.act () (), M.act_one _⟩, fun _ _ => M.act_mul trivial trivial⟩ fun _ _ => M.act_add trivial trivial, fun a => ?_⟩
  refine (congrFun (e.trans P.ranks_mod) ⟨fun _ => (), fun _ => (), a, fun _ _ => trivial⟩).trans ?_
  simp only [Rep.ranks, P, sigma_ball, Lin.Map.act, onMap_blockMap]; rfl

namespace Rep
section
variable {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {σ : J → Type} [∀ a, Finite (σ a)] {R : Rep K A σ} {V : ∀ a, K.Sub (σ a)} {X : ∀ a, K.Mod (σ a)}

abbrev Stable.pair (h : R.Stable V) : R.Pair := ⟨V, ⊥, h, .bot, bot_le, fun _ => trivial⟩

abbrev Stable.mod (h : R.Stable V) := h.pair.mod

protected theorem Stable.twist (h : (R.map sub).Stable X) (t) : (R.map sub).Stable fun a => twist t (X a) := stable_iff.2
  ⟨fun _ _ _ m => (act_twist ..).trans_le (twist_le_twist le_rfl (h.image_le m)), fun a => by
    simpa using (twist_le_sub (t := t) (X := (R.act a a 1 - 1).ker)).2 (by simpa using (stable_iff.1 h).2 a)⟩

variable (R) in
structure Lattice (V : ∀ a, K.Sub (σ a)) (X : ∀ a, K.Mod (σ a)) : Prop where
  space : R.Stable V
  stable : (R.map sub).Stable X
  bounded (a) : X a ≲ ball 0
  span_eq (a) : ValuedField.span (X a) = V a

namespace Lattice
variable (h : R.Lattice V X)

abbrev layer (t θ : ℝ) : (R.map sub).Pair :=
  ⟨_, _, h.stable.twist t, h.stable.twist (t + |θ|), fun _ => twist_le_twist (by simp) le_rfl, fun _ => show _ ≲ _ by simp⟩

abbrev cut (θ : ℝ) : (R.map sub).Pair := ⟨_, _, h.stable, h.stable.twist |θ|, fun _ => twist_le _ (abs_nonneg _), fun _ => within_twist ..⟩

theorem image_le (s : (R.map sub).Stable X) (m : A.Block) :
    (blockMap fun i j => R.act (m.src i) (m.tgt j) (m.entry i j)).act (.sigma fun i => X (m.src i)) ≤ .sigma fun j => X (m.tgt j) := by
  rw [Lin.Map.act, onMap_blockMap, Lin.Map.image_le_iff]
  refine fun x l => Lin.Map.mem_preimage.2 (Lin.Sub.mem_sigma.2 fun j => ?_)
  convert sum_mem fun i (_ : i ∈ univ) => s.mem (m.mem i j) (Lin.Sub.mem_sigma.1 l i); simp

theorem ranks_eq (P : (R.map sub).Pair) (m : A.Block) : P.mod.ranks m =
    len ((blockMap fun i j => R.act (m.src i) (m.tgt j) (m.entry i j)).act (.sigma fun i => P.top (m.src i))) (.sigma fun j => P.bot (m.tgt j)) := by
  rw [P.ranks_mod, Lin.Map.act, onMap_blockMap]; rfl

theorem ranks_layer : (h.layer t θ).mod.ranks = (h.cut θ).mod.ranks := funext fun m => by
  simp only [ranks_eq, ← twist_twist, ← hom_sigma, act_twist]
  exact len_twist _ _ _ (within_twist_iff.2 (image_le h.stable m).within)

theorem tends : Mod.Tends (fun θ => (h.cut θ).mod) id atTop h.space.mod := fun m => by
  convert (tendsto_len_twist (image_le h.stable m) (by simpa using Within.sigma fun j => h.bounded (m.tgt j))).congr'
    (f₂ := fun θ => (h.cut θ).mod.ranks m / id θ) ((eventually_ge_atTop 0).mono fun θ p => by simp [ranks_eq, abs_of_nonneg p])
  simp [Pair.ranks_mod, ranks, h.span_eq]

theorem ranks_cut (h : R.Lattice V fun a => lat (V a)) (p : 0 ≤ θ) : (h.cut θ).mod.ranks = A.depthRanks R.act V θ := funext fun m => by
  have e {α : Type} [Fintype α] (a : α → J) : (.sigma fun i => lat (V (a i))) = lat (.sigma fun i => V (a i)) := by
    rw [lat, hom_sigma, ← sigma_ball]; ext; simp [lat, forall_and, -sigma_ball]
  have := image_le h.stable m
  simp only [ranks_eq, depthRanks, ← hom_sigma, e, abs_of_nonneg p] at this ⊢
  rw [twist_lat, inf_comm, len_inf_of_le (this.trans (lat_le_sub _))]

end Lattice
end

variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {n W : ℕ} {A : Nets κ n} {S : ι → A.Parts} {ν : Nets.Sides ι κ} {σ : (κ → ℕ) → Type} [∀ a, Finite (σ a)]
  {R : Rep K A.degrees σ} {V : ∀ a, K.Sub (σ a)} {X : ∀ a, K.Mod (σ a)} {F : Nets.Functional S ν W}

variable (R S) in
structure IsSmall : Prop where
  small (i) : ∃ δ > 0, ∀ a M, (R.act a a (S i).ϖ).act M ≤ twist δ ((R.act a a 1).act M)

variable (R S) in
structure IsAdic : Prop extends R.IsSmall S where
  integral {a b s} : s ∈ A.hom a b → (R.act a b s).act (ball 0) ≤ ball 0

omit [Fintype κ] in
theorem IsAdic.lattice (r : R.IsAdic S) (h : R.Stable V) : R.Lattice V fun a => lat (V a) :=
  ⟨h, ⟨fun m l => Lin.Sub.mem_inf.2 ((Lin.Sub.mem_inf.1 l).imp ((h.map sub).mem m) fun l => r.integral m (Lin.Map.mem_image.2 ⟨_, l, rfl⟩)),
    fun l => (h.map sub).one (lat_le_sub _ l)⟩, fun _ => lat_within_ball .., fun _ => span_lat _⟩

omit [Fintype κ] in
theorem Pair.act_pow {δ i} {k : ℕ} (P : (R.map sub).Pair) (p : 0 < δ) (s : ∀ a M, (R.act a a (S i).ϖ).act M ≤ twist δ ((R.act a a 1).act M)) (l : θ / δ ≤ k)
    (h : ∀ a, twist θ (P.top a) ≤ P.bot a) (a) : P.mod.act a a ((S i).ϖ ^ k) = 0 := by
  have m : (S i).ϖ ∈ A.hom a a := Forms.mem_hom (S i).ϖ_mem
  have key (k : ℕ) : (S i).ϖ ^ k ∈ A.hom a a ∧ (R.act a a ((S i).ϖ ^ k)).act (P.top a) ≤ twist (k * δ) (P.top a) := by
    induction k with
    | zero => simpa [twist_zero] using! And.intro (A.degrees.one_mem a) (P.upper.image_le (A.degrees.one_mem a))
    | succ k ih =>
      refine ⟨pow_succ (S i).ϖ k ▸ A.degrees.mul_mem ih.1 m, ?_⟩
      have one : (R.act a a 1).act (P.top a) ≤ P.top a := P.upper.image_le (A.degrees.one_mem a)
      grw [pow_succ, R.act_mul ih.1 m, act_comp, s, one, act_twist, ih.2, twist_twist]
      exact twist_le_twist (by push_cast; linarith) le_rfl
  exact (P.act_eq_zero (key k).1).2 ((key k).2.trans ((twist_le_twist ((div_le_iff₀ p).1 l) le_rfl).trans (h a)))

omit [Fintype κ] in
theorem IsSmall.tors (r : R.IsSmall S) {P : (R.map sub).Pair} (h : ∀ a, twist θ (P.top a) ≤ P.bot a) : Nets.Tors S P.mod := fun i =>
  let ⟨_, p, s⟩ := r.small i; ⟨_, P.act_pow p s (Nat.le_ceil _) h⟩

def Lattice.number (h : R.Lattice V X) (F : Nets.Functional S ν W) : ℝ := F.number fun θ => (h.cut θ).mod.ranks

omit [Fintype κ] in
theorem Lattice.ext_cut (h : R.Lattice V X) {Θ} (e : |Θ| = |t| + |θ|) : (h.layer |t| θ).mod.Ext (h.cut Θ).mod (h.cut t).mod := by
  have le := (h.layer |t| θ).le
  refine Pair.ext_of ?_ (.trans ?_ (inf_eq_right.2 (h.cut t).le).symm) (sup_eq_left.2 (h.cut t).le) <;> simp only [e]
  exacts [inf_eq_right.2 le, sup_eq_left.2 le]

theorem Lattice.abs_number_sub_le (h : R.Lattice V X) (r : R.IsAdic S) (long : F.IsLong) (p : 0 < θ) :
    |h.number F - F (h.cut θ).mod.ranks / θ| ≤ W * (A.defect W (h.cut θ).mod / θ) := by
  have tors (t) : Nets.Tors S (h.cut t).mod := r.tors (θ := |t|) fun _ => le_rfl
  have size (W t) : A.size W (h.cut t).mod = |t| * A.size W h.space.mod := by
    simp [Nets.size, mul_sum, len_twist_self _ (abs_nonneg t) (h.bounded _), h.span_eq]
  obtain ⟨c, small⟩ : ∃ c, ∀ t, |t| ≤ θ → |F (h.cut t).mod.ranks| + W * A.defect W (h.cut t).mod ≤ c :=
    ⟨W * (θ * A.size W h.space.mod) + W * (#(Nets.window κ W) * Fintype.card κ * 2 ^ n * (θ * A.size (W + n) h.space.mod)), fun t l => by
      have := A.size_nonneg W h.space.mod; have := A.size_nonneg (W + n) h.space.mod
      grw [F.valid.abs_le (tors t), A.defect_le_size, size, size, l]⟩
  rw [← mul_div_assoc]
  refine abs_limsup_sub_le (c := c) p (mul_nonneg W.cast_nonneg (A.defect_nonneg ..)) fun k t l => ?_
  have a := long.quot k (fun j => (h.cut (t + (k - j : ℕ) * θ)).mod) (fun j => (h.layer |t + (k - (j + 1) : ℕ) * θ| θ).mod) (tors _) fun j lt => h.ext_cut <| by
    have := l.1
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_pos p, show k - j = k - (j + 1) + 1 by omega, Nat.cast_succ]; ring
  have e (t) : A.defect W (h.layer t θ).mod = A.defect W (h.cut θ).mod := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    (Mod.homology_of_ranks (c := 1) (by rw [h.ranks_layer, one_smul]) (A.isChain ..)).trans (one_mul _)
  have b := small t ((abs_of_nonneg l.1).trans_le l.2)
  simp only [h.ranks_layer, e, sum_const, card_range, nsmul_eq_mul] at a
  rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero, abs_le] at a
  have := abs_le.1 (le_refl |F (h.cut t).mod.ranks|)
  rw [abs_le]; constructor <;> linarith

end Rep
end SteinbergForms.Lifting
