import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.GeneratedSubmodule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.TwistInequalities

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along
open Inner.Folding (fresh)
open Products (GradedSubmodules)

local notation "I" => ℕ × ℕ × ℕ
local notation "Cv" => Grand.Limit.IsConvex

variable {P F ρ α β κ : Type} [Divisors P] [OpField F] [Fintype ρ] [DecidableEq ρ] [Fintype α] [Fintype β] [Fintype κ] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F]
  {Ξ : Exchange Y.C F} {T : NearSectionPair H Ξ} {V : Wide Y H} [∀ a, IsLat Y.flat.C (V.obj a)] {K : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a)} {S U : Set Site} {g h o u w : Deg H} {l : ρ → ℕ}
  {x : α → α → Matrix ρ ρ Y.flat.Fn} {out : α} {M : Y.Mod H}

section
variable {A Z : Submodule Y.flat.Cᵐᵒᵖ (V.obj g)}

theorem null_of_le (k : ∀ B, B.FG → A ≤ B → Z ≤ B) : Rk Z A = 0 := by
  have e (B) := (congrArg _ A.ker_mkQ.symm).trans (Rk.comap_eq A.mkQ_surjective B ⊥)
  obtain ⟨n, lt⟩ := ENNReal.exists_nat_gt (e ⊤ ▸ Rk_finite _ _)
  obtain ⟨f, null⟩ := Model.exists_embedding lt.le
  exact nonpos_iff_eq_zero.1 ((Rk.mono_left (k (f ∘ₗ A.mkQ).ker (Saturated.fg (QuaternionForms.saturated_bot.comap (f ∘ₗ A.mkQ))) (A.ker_mkQ.ge.trans (LinearMap.ker_le_ker_comp ..)))).trans ((e f.ker).trans null).le)

theorem toReal_of_null (k : Rk Z A = 0) : (Rk A Z).toReal = (Rk ⊤ Z).toReal - (Rk ⊤ A).toReal := by
  have x := mass_sub (le_sup_right (a := A) (b := Z))
  have y := mass_sub (le_sup_right (a := Z) (b := A))
  have e (A Z : Submodule Y.flat.Cᵐᵒᵖ (V.obj g)) : Rk (A ⊔ Z) Z = Rk A Z := ((Rk_sup_le ..).trans (by rw [Rk.eq_zero (le_refl Z), add_zero])).antisymm (Rk.mono_left le_sup_left)
  rw [e] at x y; rw [k, sup_comm, ENNReal.toReal_zero] at y
  simp only [← mass_sub le_top]; linarith

end

def IsBase (h w : Deg H) : Prop := Cv w.1 ∧ (∃ n > (0 : ℕ), Cv (h - (d / n : ℝ) • w).1) ∧ ∀ {U : P → ℝ}, Cv U → ∃ p, w.1 p < U p + h.1 p

theorem IsBase.null (k : IsBase (d := d) h w) {D : Deg H} (c : Cv (w - h - D).1) {t} : t ∈ Y.wideSec D → t = 0 := by
  rintro (e | ⟨U, u, le, -⟩); · exact e
  obtain ⟨p, lt⟩ := k.2.2 (u.add c)
  specialize le p; simp only [Submodule.coe_sub, Pi.sub_apply] at lt; linarith

section
variable (cv : Grand.Limit.IsConvex h.1) (dense : ∀ a b : Deg H, Grand.Limit.IsConvex (b - a - h).1 → IsDense V a b) (base : IsBase (d := d) h w)
include cv dense base

theorem IsSystem.grows (k : IsSystem S K (l · • h) u x) (a : ℕ) {B} : Submodule.FG B → germ S K (l · • h) u x out (g + w) (g + w + a • h) ≤ B → germ S K (l · • h) u x out g _ ≤ B := by
  obtain ⟨n, pos, fine⟩ := base.2.1
  have add {y z : Deg H} (j : ℕ) (c : Cv y.1) (e : z = j • h + y := by module) : Cv z.1 := e ▸ Divisors.add_mem ((convex P).Convex.nsmul_mem cv j) c
  refine k.mono (w := (n : ℝ)⁻¹ • w) (n := n) (Divisors.smul_mem (by positivity) base.1) (by match_scalars <;> field_simp) fun r => ?_
  obtain lt | rfl | lt := lt_trichotomy a (l r)
  · obtain ⟨j, e⟩ := Nat.exists_eq_add_of_lt lt
    exact .inr (.inl fun _ => base.null (add (y := 0) j .zero (by simp only [e]; module)))
  · exact .inl (sub_self _)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
  exact .inr (.inr ⟨add j fine, fun b c => dense _ _ (add j c)⟩)

theorem IsSystem.germ_eq [IsChain Y (l · • h)] (k : IsSystem (TestsBoundedBy.odd '' S) K (l · • h) u x) (count : U.Countable) (sub : T.free ⁻¹' S ⊆ U) (a : ℕ) : letI Z := germ (TestsBoundedBy.odd '' S) K (l · • h) u x out g (g + a • h)
    letI A := along T K U (⨆ s : fresh Y (l · • h) U, (solved K (g + l · • h) (g + l · • h + u) x out).map (operator T V g s.1)) a
    A ≤ Z ∧ ∀ B, B.FG → A ≤ B → Z ≤ B := by
  have off {s} (o : Lies Uᶜ s) : Lies (TestsBoundedBy.odd '' S)ᶜ (acting T s) := (lies_move TestsBoundedBy.odd ((lies_move T.free o).of (y := Y.seq (QuaternionForms.move T.free s)) fun _ e => by rw [← seq_smul, e])).mono <| by
    rintro _ ⟨_, ⟨t, n, rfl⟩, rfl⟩ m; exact n (sub ((TestsBoundedBy.odd.injective.mem_set_image (s := S)).1 m))
  refine .symm <| And.intro (fun B fg le => ?_) (sup_le le_sup_left (iSup₂_le fun r s => Submodule.map_le_iff_le_comap.2 (le_trans ?_ (k.keeps (by rw [add_sub_add_left_eq_sub]; exact s.2.2.1) (off s.2.2.2)))))
  swap
  · refine Submodule.map_le_iff_le_comap.2 (iSup_le fun t => ?_)
    rintro _ ⟨v, m, rfl⟩
    rw [Submodule.mem_comap, LinearMap.proj_apply, operator_apply]
    exact sum_mem fun i _ => mem_germ (deg := (l · • h)) ⟨v, m, rfl⟩ (auxMap_mem (wideSec_mono (le_of_eq (congrArg _ (by simp))) (Sites.spread_near (T := T) (o := 0) t.1 r i))) (off ((Lies.apply (x := fun a b => t.1.1 a b) t.2 r).apply i))
  obtain ⟨J, apart⟩ := exists_avoid count
  have mem {r v} {s : I → Y.Ring} (m : v ∈ roots K (l · • h) u x out g r) (p) : nearSectionMul V _ (g + a • h) (acting T s) v ∈
      along T K U (⨆ s : fresh Y (l · • h) U, (solved K (g + l · • h) (g + l · • h + u) x out).map (operator T V g s.1)) a :=
    Submodule.mem_sup_right (Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem ⟨s, p⟩ ⟨v, m.imp fun v => .imp_left fun m => Submodule.mem_iSup_of_mem 1 ⟨v, m, funext fun r => by
      rw [operator_apply, Fintype.sum_eq_single r fun _ n => by simp [n.symm]]; simpa using wideMul_acting_one_apply T _ (v r)⟩, rfl⟩))
  refine k.germ_le ((J.trans T.free).trans TestsBoundedBy.odd) (Set.disjoint_left.2 ?_) fg (le_sup_left.trans le) fun r t m => ?_
  · rintro _ ⟨t, rfl⟩ m; exact Set.disjoint_left.1 apart ⟨t, rfl⟩ (sub ((TestsBoundedBy.odd.injective.mem_set_image (s := S)).1 m))
  have add {y z : Deg H} (j : ℕ) (c : Cv y.1) (e : z = j • h + y := by module) : Cv z.1 := e ▸ Divisors.add_mem ((convex P).Convex.nsmul_mem cv j) c
  obtain lt | rfl | lt := lt_trichotomy a (l r)
  · obtain ⟨j, e⟩ := Nat.exists_eq_add_of_lt lt
    simp [base.null (add j base.1 (by simp only [e]; module)) (move_mem ((J.trans T.free).trans TestsBoundedBy.odd) m)]
  · rintro _ ⟨v, i, rfl⟩
    rw [sub_self] at m
    apply le
    simpa only [wideMul_acting_one_apply] using mem (s := 1) (k.roots_keeps (self_mem g (move_mem ((J.trans T.free).trans TestsBoundedBy.odd) m)) (fun j i r s => Apart.commute ⟨_, k.lies j i r s,
      (lies_move _ (Nominal.lies t)).mono (by rintro _ ⟨t, -, rfl⟩ m; exact Set.disjoint_left.1 apart ⟨t, rfl⟩ (sub ((TestsBoundedBy.odd.injective.mem_set_image (s := S)).1 m)))⟩) i)
      ⟨fun _ => Y.all.one_mem_sub _, acting_mem T (Y.all.one_mem_sub _), .of_fixed smul_one⟩
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_lt lt
  refine dense (g + l r • h) (g + a • h) (add (y := 0) j .zero (by rw [e]; module)) _ fg m fun s m => ?_
  have val : QuaternionForms.move ((J.trans T.free).trans TestsBoundedBy.odd) (Y.seq s) = acting T (QuaternionForms.move J s) := by simp only [acting, map_move _ Y.seq seq_smul, ← move_move]; rfl
  rw [add_sub_add_left_eq_sub] at m
  obtain ⟨γ, moved⟩ := exists_move_eq J s
  rintro _ ⟨v, i, rfl⟩
  apply le
  exact val ▸ mem i ⟨moved ▸ (Y.hasSwaps.copy γ <| m ·), val ▸ move_mem _ (Free.seq_mem m (add (y := 0) (j + 1) .zero (by rw [e]; module))),
    (lies_move J (Nominal.lies s)).mono (Set.image_univ.trans_le apart.subset_compl_right)⟩

end

theorem double (k : ∀ ⦃a b : Deg H⦄ ⦃z : Subring.center Y.Ring⦄, z.1 ∈ Y.all.sec ↑(b - a) → K a ≤ (K b).comap (nearSectionMul V a b (Y.steady z)))
    (A : Lim M V) (liftingCondition : IsFed M) {z : Fin 2 → _} {δ a : Deg H} (div : Products.Lat.Divides Y z u δ) (cv : Cv u.1) (c : Cv (a - u).1) :
    (Rk ⊤ (K (a + u))).toReal ≤ 2 * (Rk ⊤ (K a)).toReal := by
  have mem (j) : (z j).1 ∈ Y.all.sec ↑(a + u - a) := by rw [add_sub_cancel_left]; exact div.mem j
  have le : Rk ⊤ (K (a + u)) ≤ ∑ _ : Fin 2, Rk ⊤ (K a) := by
    refine (Rk.mono_left (show ⊤ ≤ ⨆ j, .map (nearSectionMul V a (a + u) (Y.steady (z j))) ⊤ from fun v _ => ?_)).trans <|
      (Rk.iSup_le_sum ..).trans (Finset.sum_le_sum fun j _ => (Rk.anti_right (Submodule.map_le_iff_le_comap.2 (k (mem j)))).trans (Rk.map_le ..))
    obtain ⟨v, rfl⟩ := A.onto _ v
    choose f m e using fun q => (Submodule.mem_iSup_iff_exists_finsupp ..).1 ((liftingCondition div (a := a) (by simpa using c) cv rfl).ge (Submodule.mem_top (x := v q)))
    choose y val using m
    rw [show v = ∑ j, fun q => f q j from funext fun q => by simp [← e q, Finsupp.sum_fintype], map_sum]
    exact sum_mem fun j _ => Submodule.mem_iSup_of_mem j ⟨A.vec a (y · j), trivial, (A.act (fun _ => mem j) (steady_mem (mem j)) _).trans (congrArg _ (funext fun q => by
      rw [← val, Over.mul, add_sub_cancel_left]))⟩
  simpa using ENNReal.toReal_mono (by simp [ENNReal.mul_ne_top, Rk_finite]) le

variable [Serves Y.C F] {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {R : GradedSubmodules M} {J : Lim M V} (big : X.IsBig H) (taut : IsTaut M) (fills : ∀ a, J.Fills (R.1 a) (K a))
include big taut fills

section
variable {deg : ρ → Deg H} (σ : Scaled (Y := Y) (GradedSubmodules.quot R) N o deg)

theorem exists_projections : ∃ Q : ∀ a, Module.End Y.flat.Cᵐᵒᵖ (V.obj a), (Q · |>.ker) = K ∧ ∀ {α β κ γ : Type} [Fintype α] [Fintype β] [Fintype κ] {a : α → Deg H} {b : β → Deg H} {c : κ → Deg H} {x}
    {t : γ → _}, IsNear a b x → (∀ g, IsNear a c (t g)) → mass (solutionSpan σ.L.wide (fun _ => .id) a b c x t) = σ.w * mass (solutionSpan V Q a b c x t) := by
  have := taut.space
  have := σ.taut.space
  choose p Q sends e f using (fills · |>.exists_ker)
  exact ⟨Q, funext f, fun m => solutionSpan_eq (.id _) σ.pos (Lim.len_eq (B := plainLim σ.L big σ.taut) (r := fun _ => .id) big sends (fun _ _ => rfl) taut.thick σ.taut.thick
    fun a s => by rw [← len_quot e]; exact σ.multiple a _ _) m⟩

include σ in
theorem isWide : IsWide K := fun a b s m v k => by
  obtain ⟨Q, rfl, h⟩ := exists_projections big taut fills σ
  specialize h (a := fun _ : Unit => a) (b := fun _ : Unit => a) (c := fun _ : Unit => b) (t := fun _ _ _ : Unit => s) (fun _ _ => self_mem a (Y.wide.one le_rfl)) fun _ _ _ => m
  rw [solutionSpan, LinearMap.ker_eq_bot_of_inverse (g := .id) (LinearMap.ext fun v => funext fun _ => by simp [nearSectionBlockMap_apply, wideMul_self_one])] at h
  simp only [Submodule.map_bot, iSup_bot, mass, Rk.eq_zero le_rfl, ENNReal.toReal_zero, zero_eq_mul, σ.pos.ne', ENNReal.toReal_eq_zero_iff, Rk_finite, or_false, false_or] at h
  simpa [nearSectionBlockMap_apply] using congrFun (eq_zero_of_null h (f := .id) bot_le (Submodule.mem_iSup_of_mem () ⟨fun _ => v, funext fun _ => by
    rw [nearSectionBlockMap_apply, Fintype.sum_unique, wideMul_self_one]; exact k, rfl⟩)) ()

theorem excess_germ {rows : ρ → Deg H} (k : IsSystem S K rows u x) {a : β → Deg H} {b : κ → Deg H} {s} (m : IsNear a b s) :
    excess (V := σ.L.wide) (fun _ => ⊥) b ((nearSectionBlockMap σ.L.wide (fun _ => .id) a b s).range ⊔ .pi .univ (germ S (fun _ => ⊥) rows u x out g <| b ·)) =
      σ.w * excess K b ((nearSectionBlockMap V (fun _ => .id) a b s).range ⊔ .pi .univ (germ S K rows u x out g <| b ·)) := by
  have := σ.taut.space
  obtain ⟨⟨Q, rfl, h⟩, γ, t, near, e⟩ := And.intro (exists_projections big taut fills σ) (exists_solutionSpan S rows u x out g a b m)
  rw [e V Q]
  exact (e σ.L.wide fun _ => .id).trans (h (fun j => Sum.rec (fun _ => k.near ..) fun _ => zero_mem _) near)

end

set_option maxHeartbeats 800000 in
theorem Term.Twists.Good.germ_near {E : Term Y H} {σ : Scaled (Y := Y) (GradedSubmodules.quot R) N o (l · • E.h)} [IsChain Y (l · • E.h)] {m γ Z model} {W : E.Twists σ m} (G : W.Good K Z γ model)
    (liftingCondition : IsFed M) (cv : Cv E.h.1) (dense : ∀ a b : Deg H, Cv (b - a - E.h).1 → IsDense V a b) {z z' : Deg H} (start : Cv g.1) (eq : ∀ i, E.g i = g + 2 ^ i • (z + z'))
    (pencil : ∀ i : ℕ, ∀ u ∈ [z, z'], Cv (2 ^ i • u).1 ∧ ∃ (y : Fin 2 → _) (δ : Deg H), Products.Lat.Divides Y y ↑(2 ^ i • u) δ) (base : ∀ n : ℕ, IsBase (d := d) E.h (n • (z + z')))
    {μ} (unit : 0 < μ ∧ ∀ i, E.μ i = 4 ^ i * μ) {u : ℕ × ℕ} {n} {x : Fin (n + 1) → Fin (n + 1) → _} (k : IsSystem (TestsBoundedBy.odd '' S) K (l · • E.h) (T.deg (whole u)) x)
    (sub : T.free ⁻¹' S ⊆ G.U) (span : ∀ i, ⨆ s : fresh Y (l · • E.h) G.U, (solved K (E.g i + l · • E.h) (E.g i + l · • E.h + T.deg (whole u)) x 0).map (operator T V (E.g i) s.1) = G.Z i) :
      ∀ a : ℕ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop, letI U := germ (TestsBoundedBy.odd '' S) K (l · • E.h) (T.deg (whole u)) x 0 (E.g j) (E.g i + a • E.h)
        Rk U (along T K G.U (G.Z i) a) = 0 ∧ W.weight i * (Rk (along T K G.U (G.Z i) a) U).toReal ≤ ε := by
  intro a ε ε0
  have same (i) := k.germ_eq (T := T) (out := 0) (g := E.g i) cv dense (base 0) G.countable sub a
  simp only [span] at same
  have le {j i} (h : j ≤ i) : ∀ B, B.FG → germ (TestsBoundedBy.odd '' S) K (l · • E.h) (T.deg (whole u)) x 0 (E.g i) (E.g i + a • E.h) ≤ B →
      germ (TestsBoundedBy.odd '' S) K (l · • E.h) (T.deg (whole u)) x 0 (E.g j) _ ≤ B := by
    rw [← show E.g j + (2 ^ i - 2 ^ j) • (z + z') = E.g i by rw [eq, eq, add_assoc, ← add_nsmul, Nat.add_sub_cancel' (Nat.pow_le_pow_right two_pos h)]]
    exact fun _ => k.grows cv dense (base _) a
  have steady (g) ⦃a b : Deg H⦄ ⦃z : Subring.center Y.Ring⦄ (m : z.1 ∈ Y.all.sec ↑(b - a)) := k.keeps (g := g) (o := 0) (steady_mem m)
    (.of_fixed fun γ => (seq_smul ..).symm.trans (congrArg Y.seq (funext fun _ => smul_central γ z)))
  generalize germ (TestsBoundedBy.odd '' S) K (l · • E.h) (T.deg (whole u)) x 0 = U at le steady same
  replace le {j i} (h : j ≤ i) := null_of_le (le h)
  let c (j i) := (Rk ⊤ (U (E.g j) (E.g i + a • E.h))).toReal / 4 ^ i
  have anti (j) : Antitone (c j) := antitone_nat_of_succ_le fun i => by
    obtain ⟨⟨p, _, _, x⟩, q, _, _, y⟩ := List.forall_iff_forall_mem.2 (pencil i)
    have row : Cv (g + a • E.h).1 := start.add ((convex P).Convex.nsmul_mem cv a)
    replace x := double (steady (E.g j)) J liftingCondition x p (a := E.g i + a • E.h) (by rw [show E.g i + a • E.h - 2 ^ i • z = g + a • E.h + 2 ^ i • z' by rw [eq]; module]; exact row.add q)
    replace y := double (steady (E.g j)) J liftingCondition y q (a := E.g i + a • E.h + 2 ^ i • z)
      (by rw [show E.g i + a • E.h + 2 ^ i • z - 2 ^ i • z' = g + a • E.h + 2 ^ i • z + 2 ^ i • z by rw [eq]; module]; exact (row.add p).add p)
    rw [show E.g i + a • E.h + 2 ^ i • z + 2 ^ i • z' = E.g (i + 1) + a • E.h by rw [eq, eq]; module] at y
    dsimp only [c]; grw [y, x]; exact le_of_eq (by field_simp; ring)
  have gap {j i} (h : j ≤ i) : (Rk (U (E.g i) (E.g i + a • E.h)) (U (E.g j) _)).toReal = 4 ^ i * (c j i - c i i) := by
    rw [toReal_of_null (le h)]; dsimp only [c]; field_simp
  have low {j i} (h : j ≤ i) : c i i ≤ c j i := sub_nonneg.1 (nonneg_of_mul_nonneg_right (gap h ▸ ENNReal.toReal_nonneg) (by positivity))
  have lim := tendsto_atTop_ciInf (f := fun i => c i i) (fun j i h => (low h).trans (anti j h)) ⟨0, Set.forall_mem_range.2 fun _ => by positivity⟩
  generalize ⨅ i, c i i = r at lim
  filter_upwards [((lim.sub_const r).const_mul (m / μ)).eventually_lt_const (u := ε) (by simpa)] with j small
  filter_upwards [((W.unit.div_const μ).mul (lim.const_sub (c j j))).eventually_le_const small, eventually_ge_atTop j] with i small h
  refine ⟨nonpos_iff_eq_zero.1 ((Rk.triangle _ (U (E.g i) _) _).trans (by rw [le h, null_of_le (same i).2, add_zero])), le_trans ?_ small⟩
  have := unit.1; have : 0 ≤ W.weight i := div_nonneg σ.pos.le (by positivity)
  grw [ENNReal.toReal_mono (Rk_finite _ _) (Rk.mono_left (same i).1), gap h, anti j h, unit.2]; exact le_of_eq (by unfold Term.Twists.weight; field_simp)

set_option maxHeartbeats 1200000 in
theorem Term.Twists.Good.exists_germ {E : Term Y H} {σ : Scaled (Y := Y) (GradedSubmodules.quot R) N o (l · • E.h)} [IsChain Y (l · • E.h)] {m γ Z model} {W : E.Twists σ m} (G : W.Good K Z γ model)
    (liftingCondition : IsFed M) (cv : Cv E.h.1) (dense : ∀ a b : Deg H, Cv (b - a - E.h).1 → IsDense V a b) {z z' : Deg H} (start : Cv g.1) (eq : ∀ i, E.g i = g + 2 ^ i • (z + z'))
    (pencil : ∀ i : ℕ, ∀ u ∈ [z, z'], Cv (2 ^ i • u).1 ∧ ∃ (y : Fin 2 → _) (δ : Deg H), Products.Lat.Divides Y y ↑(2 ^ i • u) δ) (base : ∀ n : ℕ, IsBase (d := d) E.h (n • (z + z')))
    {μ} (unit : 0 < μ ∧ ∀ i, E.μ i = 4 ^ i * μ) : ∃ (n : ℕ) (x : Fin (n + 1) → Fin (n + 1) → Matrix ρ ρ Y.flat.Fn) (u : Deg H) (S : Set Site), IsSystem (TestsBoundedBy.odd '' S) K (l · • E.h) u x ∧
      ∀ a : ℕ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop, letI U := germ (TestsBoundedBy.odd '' S) K (l · • E.h) u x 0 (E.g j) (E.g i + a • E.h)
        Rk U (along T K G.U (G.Z i) a) = 0 ∧ W.weight i * (Rk (along T K G.U (G.Z i) a) U).toReal ≤ ε := by
  obtain ⟨n, x, u, S, count, sub, lies, near, span, -⟩ := G.system
  have k : IsSystem (TestsBoundedBy.odd '' S) K (l · • E.h) (T.deg (whole u)) x :=
    ⟨isWide big taut fills σ, count.image _, fun j i r s => wideSec_mono (le_of_eq (congrArg _ (by dsimp only; abel))) (near j i r s), fun _ _ _ _ => lies_move _ (lies ..)⟩
  exact ⟨n, x, _, S, k, G.germ_near (S := S) (u := u) (x := x) big taut fills liftingCondition cv dense start eq pencil base unit k sub span⟩

end FormsAsCovers.Summit.Prime.Ends
