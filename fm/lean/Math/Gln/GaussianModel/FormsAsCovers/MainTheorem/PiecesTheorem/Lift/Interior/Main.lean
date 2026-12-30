import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.LocalMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.AmpleScalarBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.FittingLemma

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open Grand Grand.Variety Topology Yoneda
open Split (row bar whole IsFlat)
open RamanujanBound (Axes)
open Transport (Same)

variable {B : Ground} {A : B.Tame tripleUltrafilter} {k : ℕ} {δ : ℝ} {h : Deg H} {U V : GradedSubmodules M}

section
variable (R : Inner Y H A)

def rank (a b : Deg H) : ℝ := Mx.rk (R.act a b 1)

def interiorKoszulLength (z : Fin k → Subring.center (Y.all.Alg H)) (e a : Deg H) : ℝ := letI b (U : Finset (Fin k)) := a + #U • e
  ∑ U, rank R (b U) (b U) - 2 * Mx.rk (.of fun j i : Σ U, Fin (R.n (b U)) => R.act (b i.1) (b j.1) (fun _ => Y.all.value (RamanujanBound.Koszul.coef z j.1 i.1).1) j.2 i.2)

def IsRound (h a : Deg H) (δ : ℝ) : Prop := ∀ (𝔸 : Axes (Y.all.deg H) d) [Same (Y.all.axes H) 𝔸], 𝔸.h = h → interiorKoszulLength R 𝔸.cen h a ≤ δ

end

variable {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {E : Yoneda.Exchange Y.C F} {T : NearSectionPair H E} {Z : Sites T A}

variable (Z o U) in
structure Face where
  big : X.IsBig H
  clears : T.Clears
  standard : ∃ (Ω : Type) (_ : OpField Ω) (φ : F →ₒ Ω), Nonempty (Standard E φ T.reserved)
  Q : Y.Mod H
  taut : IsTaut Q
  π : M ⟶ Q
  onto (a : Deg H) : Function.Surjective (π.app a)
  ker (a : Deg H) : (π.app a).hom.ker = U.1 a
  L : Flat fun _ => Q
  n : Deg H → ℕ
  R (a : Deg H) : Cvx a.1 → Z.Row L (a + o) (n a)
  size (a : Deg H) : n a = ⌈T.limit Q (a + o)⌉₊

local notation:max "⟪" a ", " i "⟫" => a + o + T.deg (((i : ℕ) : ℝ), ((i : ℕ) : ℝ))

theorem coef_mem {z : Fin k → Subring.center _} (m : ∀ i, (z i).1 ∈ Y.all.deg H e) (a U V) : (RamanujanBound.Koszul.coef z U V).1 ∈ Y.all.deg H (a + #U • e - (a + #V • e)) := by
  rw [RamanujanBound.Koszul.coef, AddSubmonoidClass.coe_finsetSum]; refine sum_mem fun i n => ?_
  split_ifs with h; swap; · exact zero_mem _
  rw [← card_erase_add_one n, h, show a + (#V + 1) • e - (a + #V • e) = e by module]; exact zsmul_mem (m i) _

theorem le_of_frequently {f : ℕ → ℝ} {r} (t : Tendsto (fun i : ℕ => f i / i ^ 2) atTop (𝓝 r)) (h : ∃ᶠ i : ℕ in atTop, f i ≤ δ * i ^ 2) : r ≤ δ :=
  isClosed_Iic.mem_of_frequently_of_tendsto (h.mp ((eventually_gt_atTop 0).mono fun _ _ => (div_le_iff₀ (by positivity)).2)) t

namespace Face
variable (q : Face o U Z)

abbrev inner := Sites.inner q.R

theorem exists_factor {Q : Y.Mod H} (g : M ⟶ Q) (l : ∀ a, U.1 a ≤ (g.app a).hom.ker) : ∃ f : q.Q ⟶ Q, ∀ a v, f.app a (q.π.app a v) = g.app a v := by
  have each a : ∃ f : q.Q.obj a ⟶ Q.obj a, ∀ v, f (q.π.app a v) = g.app a v :=
    ⟨ModuleCat.ofHom ((q.π.app a).hom.ker.liftQ _ ((q.ker a).trans_le (l a)) ∘ₗ ((q.π.app a).hom.quotKerEquivOfSurjective (q.onto a)).symm.1), fun v => by simp⟩
  choose f e using each
  have comm {Q} (π : M ⟶ Q) a b x v : Q.act a b x (π.app a v) = π.app b (M.act a b x v) := congr($((π.comm a b x).symm) v)
  exact ⟨RamanujanBound.GrMod.homMk f fun a b x _ => ModuleCat.hom_ext (LinearMap.ext ((q.onto a).forall.2 fun v => by simp [comm, e])), e⟩

include q in
theorem nonempty {M : Y.Mod H} {V : GradedSubmodules M} (pencils : T.HasPencils) (taut : IsTaut M) (liftingCondition : IsFed M) (c : Cvx (o - T.deg 1).1) (calm : Ends.HasSmallDefect V) (fg : ∀ a, (V.1 a).FG) : Nonempty (Face o V Z) :=
  have t := calm.quot taut fg
  have gen {a : Deg H} (k : Cvx a.1) : T.Generates (t.flat q.big) (a + o) := pencils.of_taut (v := 1) q.big t (liftingCondition.quot V) _ one_pos one_pos (convex_add k c)
  ⟨q.big, q.clears, q.standard, _, t, GradedSubmodules.proj V, fun _ => Submodule.mkQ_surjective _, fun _ => Submodule.ker_mkQ _, _, (⌈T.limit (Y := Y) (GradedSubmodules.quot V) <| · + o⌉₊),
    fun _ k => (Z.nonempty_row (gen k) ((gen k).nonempty_limit _).some).some, fun _ => rfl⟩

variable [HasLengths M]

instance : HasLengths q.Q := (⟨q.taut.isOver · |>.finite⟩)

theorem reach_eq (a b) : reach q.Q a b 1 = bar U a b := by
  rw [bar, ← q.ker, ex_eq, ← dim_map_eq_sub_dim_inf_ker, ← LinearMap.range_comp, ← ModuleCat.hom_comp, q.π.comm, ModuleCat.hom_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (q.onto a))]; rfl

theorem bar_self (a) : bar U a a = row U a := congrArg (ex · _) (LinearMap.range_eq_top.2 fun v => ⟨v, mul_self v⟩)

theorem tendsto_bar (p : Cvx a.1) (c : Cvx b.1) (l : a ≤ b) : Tendsto (fun i : ℕ => bar U ⟪a, i⟫ ⟪b, i⟫ / i ^ 2) atTop (𝓝 (rank q.inner a b)) := by
  obtain ⟨_, _, _, ⟨W⟩⟩ := q.standard
  convert Sites.tendsto_blockRank (α := Unit) (β := Unit) W q.clears q.big q.taut q.R (s := fun _ _ => 1) (fun _ => p) (fun _ => c)
    fun _ _ => ⟨p, c, fun _ => Y.all.one (sub_nonneg.2 l)⟩ using 2
  · rw [blockRank_unit, ← q.reach_eq, Model.reach, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  exact (Mx.rk_submatrix (q.inner.act a b 1) (Equiv.uniqueSigma fun _ : Unit => _) (Equiv.uniqueSigma fun _ : Unit => _)).symm

theorem tendsto_row (p : Cvx a.1) : Tendsto (fun i : ℕ => row U ⟪a, i⟫ / i ^ 2) atTop (𝓝 (rank q.inner a a)) := by simpa only [bar_self] using q.tendsto_bar p p le_rfl

theorem interiorKoszulLength_eq_sum_sub_blockRank (z : Fin k → _) {b} (eq : ∀ U : Finset (Fin k), a + #U • e = b U) :
    Products.Rough.submoduleKoszulLength z e (whole U) a = ∑ T, row U (b T) - 2 * blockRank q.Q b b fun U T => (RamanujanBound.Koszul.coef z U T).1 := by
  obtain rfl := funext eq
  have := Split.homol_range (Products.Rough.onChains (k := k) q.π e a) (Products.Rough.onChains_diff (z := z) _)
  rw [LinearMap.range_eq_top.2 (Function.Surjective.piMap fun _ => q.onto _), show (Products.Rough.onChains (k := k) q.π e a).ker = Products.Rough.chains e U 0 a from
    (Submodule.ext fun v => funext_iff.trans (.trans (forall_congr' fun _ => (SetLike.ext_iff.1 (q.ker _) _).trans true_imp_iff.symm) Submodule.mem_pi.symm)).trans
      Products.Rough.chains_zero.symm] at this
  rw [Split.koszulLength_whole, Split.chains_top, ← this, Products.Rough.homol, Submodule.map_top, ← Split.chains_top, Split.dim_chains]
  simp only [← bar_self, ← q.reach_eq, reach_one]; rfl

theorem tendsto_interiorKoszulLength_div_sq {z : Fin k → _} (m : ∀ i, Subtype.val (z i) ∈ Y.all.deg H e) (p : Cvx a.1) (c : Cvx e.1) :
    Tendsto (fun i : ℕ => Products.Rough.submoduleKoszulLength z e (whole U) ⟪a, i⟫ / i ^ 2) atTop (𝓝 (interiorKoszulLength q.inner z e a)) := by
  obtain ⟨_, _, _, ⟨W⟩⟩ := q.standard
  have cv (U : Finset (Fin k)) : Cvx (a + #U • e).1 := p.add (convex_nsmul c _)
  have mem := coef_mem m a
  refine ((tendsto_finsetSum _ fun U _ => q.tendsto_row (cv U)).sub ((Sites.tendsto_blockRank W q.clears q.big q.taut q.R cv cv
    fun U V => ⟨cv V, cv U, fun _ => Y.all.value_mem (mem U V)⟩).const_mul 2)).congr fun i => ?_
  rw [q.interiorKoszulLength_eq_sum_sub_blockRank z (b := fun U => ⟪a + #U • e, i⟫) fun _ => by abel]
  simp only [Y.all.of_value (mem _ _), ← sum_div]; ring

end Face

theorem eventually_isFlat (d m : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ {P F ι : Type} [Divisors P] [OpField F] [Fintype ι] {X : Summit.Model P d} {Y : X.Over} {H} [Consts Y.C F] [Serves Y.C F] {E}
    {T : NearSectionPair (Y := Y) (F := F) H E} {B} {A : Ground.Tame B tripleUltrafilter} {Z : Sites T A} {M : Y.Mod H} [HasLengths M] {U : GradedSubmodules M} {o h a : Deg H} (q : Face o U Z) {k : ι → ℕ} {e : ι → Deg H}
    (z : ∀ i, Fin (k i) → _) {δ}, Fintype.card ι ≤ m → (∀ i, k i ≤ m ∧ Cvx (e i).1 ∧ ∀ j, Subtype.val (z i j) ∈ Y.all.deg H (e i)) → Cvx h.1 → Cvx (m • ∑ i, e i - h).1 → 0 < δ →
    (∀ j : ℤ, |j| ≤ C → ∀ n : ι → ℤ, (∀ l, |n l| ≤ C) → letI b := a + j • h + ∑ l, n l • e l; Cvx b.1 ∧ ∀ i, interiorKoszulLength q.inner (z i) (e i) b ≤ δ) →
    ∀ᶠ i : ℕ in atTop, IsFlat (whole U) h (a + o + T.deg (i, i)) (2 * C * δ * i ^ 2) := by
  classical
  filter_upwards [Split.eventually_isFlat d m] with C key P F ι _ _ _ X Y H _ _ E T B A Z M _ U o h a q k e z δ few good cv dom pos small
  have each j (p : j ∈ Icc (-C : ℤ) C) n (r : n ∈ Fintype.piFinset fun _ : ι => Icc (-C : ℤ) C) i :=
    have s := small j (abs_le.2 (mem_Icc.1 p)) n fun l => abs_le.2 (mem_Icc.1 (Fintype.mem_piFinset.1 r l))
    (q.tendsto_interiorKoszulLength_div_sq (good i).2.2 s.1 (good i).2.1).eventually_le_const ((s.2 i).trans_lt (lt_two_mul_self pos))
  filter_upwards [eventually_gt_atTop 0, (eventually_all_finset _).2 fun j p => (eventually_all_finset _).2 fun n r => eventually_all.2 (each j p n r)] with i _ le
  refine (key z (δ := 2 * δ * i ^ 2) few (good · |>.1) (good · |>.2.2) cv dom (by positivity) fun j p n r l => (div_le_iff₀ (by positivity)).1 ?_).mono (by linarith)
  convert le j (mem_Icc.2 (abs_le.1 p)) n (Fintype.mem_piFinset.2 fun l => mem_Icc.2 (abs_le.1 (r l))) l using 3; abel

theorem Face.isRound [HasLengths M] (q : Face o U Z) (p : Cvx a.1) (c : Cvx h.1) (f : ∃ᶠ i : ℕ in atTop, IsFlat (whole U) h ⟪a, i⟫ (δ * i ^ 2)) : IsRound q.inner h a δ := by
  rintro 𝔸 _ rfl; exact le_of_frequently (q.tendsto_interiorKoszulLength_div_sq (z := 𝔸.cen) 𝔸.mem p c) (f.mono fun _ f => f 𝔸 rfl)

variable (S : Odd M) {ρ σ : Sect Y H} {Γ : Finset (Deg H)} {t D : Deg H}

variable (o T) in
abbrev Halved (ρ σ : Sect Y H) (Γ : Finset (Deg H)) (t D : Deg H) (δ : ℝ) : Prop := ∃ᶠ i : ℕ in atTop, ∀ a ∈ Γ, Parted (S.ker ρ) (S.ker (ρ * σ)) (S.rest ρ σ) ⟪a + t, i⟫ (δ * i ^ 2) ∧
  ∀ v ∈ Set.Icc 0 D, Cvx (a + v).1 → Split.loss (S.ker (ρ * σ)) ⟪a + t, i⟫ ⟪a + v + t, i⟫ ≤ δ * i ^ 2

variable {S} [HasLengths M]

theorem Halved.loss_le (f : Halved o T S ρ σ Γ t D δ) (j : Face o (S.ker (ρ * σ)) Z) (m : a ∈ Γ) (ct : Cvx t.1) (p : Cvx a.1) (i : e ∈ Set.Icc 0 D) (c : Cvx (a + e).1) :
    rank j.inner (a + t) (a + t) + rank j.inner (a + e + t) (a + e + t) - 2 * rank j.inner (a + t) (a + e + t) ≤ δ :=
  le_of_frequently ((((j.tendsto_row (p.add ct)).add (j.tendsto_row (c.add ct))).sub ((j.tendsto_bar (p.add ct) (c.add ct) (by simpa using i.1)).const_mul 2)).congr
    fun _ => by rw [Split.loss]; ring) (f.mono fun _ h => (h a m).2 e i c)

theorem Odd.bar_rest {y s : Sect Y H} (pos : 0 ≤ D) (eq : σ * y = ⟨D, 1, Y.all.one pos⟩ * s) (h : b + s.e = a) : bar (S.rest ρ σ) a (a + D) ≤ dim M a - reach M b a s.s := by
  have deg : b + y.e + σ.e = a + D := by have e : σ.e + y.e = D + s.e := congrArg Sect.e eq; linear_combination (norm := abel) h + e
  rw [Split.bar_eq, ← S.rank (s.mem_of h.le), ex_eq, top_inf_eq]
  refine sub_le_sub_left (dim_submodule_mono ?_) _
  rintro _ ⟨v, rfl⟩
  exact Submodule.mem_sup_left (((S.shift σ).map_apply deg ⊤).ge ⟨S.app y.s b _ v, trivial, (S.comp (y.mem_of le_rfl) (σ.mem_of deg.le) v).trans <|
    congr(S.app ($eq).s b _ v).trans <| (S.comp (s.mem_of h.le) (Y.all.one (by simpa)) v).symm.trans (S.central 1 (Y.all.one (by simpa)) _)⟩)

theorem exists_round (d : ℕ) : ∃ C : ℕ, ∀ {P F : Type} [Divisors P] [OpField F] {X : Summit.Model P d} {Y : X.Over} {H} [Consts Y.C F] [Serves Y.C F] {E}
    {T : NearSectionPair (Y := Y) (F := F) H E} {B} {A : Ground.Tame B tripleUltrafilter} {Z : Sites T A} {M : Y.Mod H} [HasLengths M] {S : Odd M} {ρ σ Γ} {o t D a p : Deg H} {δ} (q : Face o (S.ker ρ) Z),
    Halved o T S ρ σ Γ t D δ → Commute ρ σ → 0 < δ → Cvx t.1 → IsAmple (Y.all.rich H) p → (∀ n : ℤ, |n| ≤ C → a + n • p ∈ Γ ∧ Cvx (a + n • p).1 ∧ IsRound q.inner p (a + n • p + t) δ) →
    (∀ r : Face o (S.rest ρ σ) Z, IsRound r.inner p (a + t) (C * δ)) ∧ ∀ (j : Face o (S.ker (ρ * σ)) Z) (v w), 0 ≤ w → Cvx (p + w).1 →
      (∀ n : ℤ, |n| ≤ C → v + n • w ∈ Set.Icc 0 D ∧ Cvx (a + n • p + (v + n • w)).1) → IsRound j.inner (p + w) (a + v + t) (C * δ) := by
  obtain ⟨N, one, flat⟩ := ((eventually_ge_atTop 1).and (eventually_isFlat d (d + 1))).exists
  obtain ⟨K, long, big, round⟩ := ((eventually_ge_atTop (d + 1)).and ((eventually_ge_atTop (1 + 2 ^ (d + 2))).and (eventually_round d))).exists
  refine ⟨K * (2 * N) + K + 2 * N, fun {P F _ _ X Y H _ _ E T B A Z M _ S ρ σ Γ o t D a p δ} q f comm pos ct am good => ?_⟩
  generalize eq : K * (2 * N) = L at good ⊢
  have le (i : ℕ) : K * (2 * N * δ * i ^ 2) ≤ ↑(L + K + 2 * N) * δ * i ^ 2 := by rw [← mul_assoc, ← mul_assoc]; gcongr; norm_cast; omega
  have less (i : ℕ) : δ * i ^ 2 ≤ 2 * N * δ * i ^ 2 := by grw [← one]; push_cast; gcongr; linarith
  have each n (m : n ∈ Icc (-K : ℤ) K) := flat (ι := Unit) (a := a + n • p + t) q (e := fun _ => p) (fun _ => am.axes.cen) (by simp) (fun _ => ⟨le_rfl, am.cv, am.axes.mem⟩) am.cv
    (convex_of (convex_nsmul am.cv d) (by rw [Fintype.sum_unique]; module)) pos fun j x l y => by
      obtain ⟨-, c, r⟩ := good (n + j + l default) (by specialize y default; rw [mem_Icc] at m; rw [abs_le] at *; omega)
      rw [Fintype.sum_unique, show a + n • p + t + j • p + l default • p = a + (n + j + l default) • p + t by module]
      exact ⟨c.add ct, fun _ => r am.axes rfl⟩
  replace f := (f.and_eventually ((eventually_all_finset _).2 each)).mono fun i h (n : ℤ) (m : |n| ≤ K) =>
    have k := h.1 _ (good n (by omega)).1
    And.intro (h.2 n (mem_Icc.2 (abs_le.1 m))) (And.intro (k.1.imp (·.trans (less i)) (·.trans (less i))) k.2)
  have sub : S.ker ρ ≤ S.ker (ρ * σ) := comm.eq ▸ S.ker_le
  refine ⟨fun r => r.isRound (convex_add (good 0 (by positivity)).2.1 ct) am.cv (f.mono fun i h => ?_), fun j v w z c near =>
    j.isRound (convex_add (near 0 (by positivity)).2 ct) c (f.mono fun i h => ?_)⟩
  · refine (flat_parts (δ := 2 * N * δ * i ^ 2) (by simpa using (h 0 (by simp)).1) le_sup_right sub fun n l => .symm ?_).mono (le_trans (by gcongr; norm_cast) (le i))
    rw [show a + t + o + T.deg (i, i) + n • p = a + (n : ℤ) • p + t + o + T.deg (i, i) by module]; exact (h n (by rw [Nat.abs_cast]; omega)).2.1
  refine (round (N := S.rest ρ σ) (a := a + t + o + T.deg (i, i)) sub le_sup_right am (le_add_of_nonneg_right z) c fun n m => ?_).mono (le i)
  obtain ⟨⟨x, y, k⟩, mem, c⟩ := And.intro (h n m) (near n (by omega))
  rw [show a + t + o + T.deg (i, i) + n • p = a + n • p + t + o + T.deg (i, i) by module,
    show a + v + t + o + T.deg (i, i) + n • (p + w) = a + n • p + (v + n • w) + t + o + T.deg (i, i) by module]
  exact ⟨by simpa using mem.1, x, y, (k _ mem c).trans (less i)⟩

theorem exists_coarse (d : ℕ) : ∃ N : ℕ, ∀ m, ∀ᶠ i in atTop, ∃ C : ℕ, ∀ {P F ι : Type} [Divisors P] [OpField F] [Fintype ι] {X : Summit.Model P d} {Y : X.Over} {H} [Consts Y.C F]
    [Serves Y.C F] {E} {T : NearSectionPair (Y := Y) (F := F) H E} {B} {A : Ground.Tame B tripleUltrafilter} {Z : Sites T A} {M : Y.Mod H} [HasLengths M] {U : GradedSubmodules M} {o h a : Deg H} (q : Face o U Z) {k : ι → ℕ}
    {e : ι → Deg H} (z : ∀ i, Fin (k i) → _) {δ}, Fintype.card ι ≤ m → (∀ i, k i ≤ m ∧ Cvx (e i).1 ∧ ∀ j, Subtype.val (z i j) ∈ Y.all.deg H (e i)) → IsAmple (Y.all.rich H) h →
    Cvx (m • ∑ i, e i - h).1 → 0 < δ →
    (∀ j : ℤ, |j| ≤ N * 2 ^ i → ∀ n : ι → ℤ, (∀ l, |n l| ≤ 2 ^ i) → letI b := a + j • h + ∑ l, n l • e l; Cvx b.1 ∧ ∀ i, interiorKoszulLength q.inner (z i) (e i) b ≤ δ) →
    IsRound q.inner (2 ^ i • h) a (C * δ) := by
  obtain ⟨D, D0, double⟩ := ((eventually_gt_atTop 0).and (eventually_isFlat d (d + 2))).exists
  refine ⟨3 * D + 1, fun m => ?_⟩
  obtain ⟨C, C0, first⟩ := ((eventually_gt_atTop 0).and (eventually_isFlat d m)).exists
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (C : ℤ)] with i large
  refine ⟨(2 * D) ^ i * (2 * C), fun {P F ι _ _ _ X Y H _ _ E T B A Z M _ U o h a} q k e z δ few good am dom pos small => ?_⟩
  have all (j : ℤ) (l : |j| ≤ ↑(3 * D + 1) * 2 ^ i) : Cvx (a + j • h).1 := by simpa using (small j l 0 (by simp)).1
  have key (l : ℕ) : ∀ j : ℤ, |j| + C + 3 * D * 2 ^ l ≤ ↑(3 * D + 1) * 2 ^ i → IsRound q.inner (2 ^ l • h) (a + j • h) ((2 * D) ^ l * (2 * C) * δ) := by
    induction l with (intro j le; have cv := all j (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) le))
    | zero =>
      rw [pow_zero, one_smul, pow_zero, one_mul]
      refine q.isRound cv am.cv (first q z few good am.cv dom pos fun x p n r => ?_).frequently
      simpa only [add_smul, add_assoc] using small (j + x) (by linarith [abs_add_le j x]) n (r · |>.trans large)
    | succ l ih =>
      rw [show (2 * D : ℝ) ^ (l + 1) * (2 * C) * δ = 2 * D * ((2 * D) ^ l * (2 * C) * δ) by ring]
      have c := convex_nsmul am.cv (2 ^ (l + 1))
      replace am : IsAmple (Y.all.rich H) (2 ^ l • h) := Nat.cast_smul_eq_nsmul ℝ _ h ▸ am.smul (by positivity)
      refine q.isRound cv c (double (ι := Unit) q (e := fun _ => 2 ^ l • h) (fun _ => am.axes.cen) (by simp) (fun _ => ⟨by simp, am.cv, am.axes.mem⟩) c
        (convex_of (convex_nsmul am.cv d) (by rw [Fintype.sum_unique]; module)) (by positivity) fun x p n r => ?_).frequently
      have near : |j + (2 * x + n default) * 2 ^ l| + C + 3 * D * 2 ^ l ≤ ↑(3 * D + 1) * 2 ^ i := by
        grw [abs_add_le, abs_mul, abs_add_le, abs_mul, p, r default, ← le, abs_pow, abs_two, pow_succ]; linarith
      rw [Fintype.sum_unique, show a + j • h + x • 2 ^ (l + 1) • h + n default • 2 ^ l • h = a + (j + (2 * x + n default) * 2 ^ l) • h by module]
      exact ⟨all _ (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) near), fun _ => ih _ near am.axes rfl⟩
  simpa using key i 0 (by push_cast; linarith [abs_zero (α := ℤ)])

end FormsAsCovers.Summit.Prime.Interior
