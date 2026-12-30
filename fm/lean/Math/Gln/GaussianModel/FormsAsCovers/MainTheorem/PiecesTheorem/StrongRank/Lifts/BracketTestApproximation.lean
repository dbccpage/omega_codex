import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Lifts.RayIndependence

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open Prime.Inner Inner.Folding Inner.Folding.Term
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Ground.Cell (limit)
open Generic (gap koszul Casts IsNear reach)
open Transport.Frame (rowModuleFunctor gauge_eq)
open RamanujanBound (elen)
open scoped ENNReal

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N K W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y Z X₁ Y₁ : c.Sub} {a : Deg H} {C l L ε : ℝ}
  (S : F.Term p R f Θ W) {U : ∀ m, Generic.Part (Q.module h c m)} {N' : ℕ} [NeZero N'] {Θ' : Ray 𝕐 H N'} {η ℓ : ℝ}

variable (c) in
def plain (m) : ((R.twist S.cv).cone h c m).Onto ((Q.cone h c m).twist S.cv) := { S.π.onto (h := h) S.cv c m (RingHom.id _) S.site (S.full c m) with }

def base (U : ∀ m, Generic.Part (Q.module h c m)) (m) := (plain c S m).pull (shift S.cv (U m))

theorem steady_base (T : IsAlong R p f Θ') (ext : ∀ m, Lift.Extends F p (Z m) (U m)) : ((T.ready.twist S.cv).weak c).Steady (base S U) := fun m z n a (q : Cvx a.1) => by
  obtain ⟨y, k, e⟩ : ∃ y, p.Mem z.g y ∧ 𝕐.all.value z.x = y := by
    obtain rfl | (n : z ∈ (Θ'.D.κ m).unit) := n; exact ⟨_, T.poles.1, Tests.Filtration.value_of (p.sec T.poles.1)⟩
    rw [Θ'.on.kind] at n; obtain rfl := n; exact ⟨1, T.poles.2, (congrArg _ (ite_eq_left Θ'.le.1)).trans (Tests.Filtration.value_of (𝕐.all.one Θ'.le.1))⟩
  have r : Cvx (a + z.g : Deg H).1 := up (p.isConvex k) q; have mem (a : Deg H) : z.x ∈ 𝕐.all.deg H (a + z.g - a) := by rw [add_sub_cancel_left]; exact z.mem
  have act a : (Q.module h c m).act a (a + z.g) z.x = ModuleCat.ofHom ((Q.cone h c m).step (Model.Over.mem_step (p.sec k) a)) := by rw [(Q.cone h c m).act_eq (mem a)]; simp only [e]
  have := ((Q.cone h c m).twist S.cv).isLat q; have := ((Q.cone h c m).twist S.cv).isLat r
  refine (plain c S m).steady q r (mem a) ((((T.ready.twist S.cv).weak c).weak m).unit q z n rfl).2 (LinearMap.ker_eq_bot.1 (le_bot_iff.1 (saturated_bot ?_)))
    (shift_steady _ q r (mem a) ?_)
  · rw [ker_twist _ _ q r (mem a), add_right_comm, act]; exact Rk.eq_zero (LinearMap.ker_eq_bot.2 (Poles.bijective c m k _).1).le
  rw [add_right_comm, act]
  exact (congrArg _ (Submodule.ext fun _ => ((ext m).steady k _ (up S.cv q)).symm)).trans (Submodule.map_comap_eq_of_surjective (Poles.bijective c m k _).2 _)

theorem moved_base (U : ∀ m, Generic.Part (Q.module h c m)) (m) : Moved (U m) ⊤ (base S U m) (base S ⊤ m) S.o :=
  ⟨fun q => finite_mod _ _ (up S.cv q), fun q => ((plain c S m).same.gap q).trans (gap_shift S.cv q), fun x y z => ((plain c S m).same.rank x y z).trans (rank_shift S.cv x y z)⟩

theorem val_act {V : Type} [OpField V] {n} (D : Weak.Cone V 𝕐 n) {b : Deg H} {x} (p : Cvx a.1) (q : Cvx b.1) (k : x ∈ 𝕐.all.deg H (b - a)) (v) :
    D.val q ((D.module.act a b x).hom v) = D.act a b (𝕐.all.value x) *ᵥ D.val p v := by
  simpa using Weak.Cone.Onto.val_act (C := D) (Q := D) ⟨fun _ => 1, by simp, by simp⟩ p q k v

theorem rank_finite {V α β : Type} [OpField V] [Fintype α] [Fintype β] {M : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Vᵐᵒᵖ)} {a : α → _} {b : β → _} {s} (k : ∀ j, elen (M.obj (b j)) ≠ ∞) :
    Rk (Generic.matrix M a b s).range ⊥ ≠ ∞ :=
  have _ j : Products.Rough.Finite' V (M.obj (b j)) := ⟨by rw [← gauge_eq, ← Generic.elen_eq_top_bot]; exact k j⟩; Rk.ne_top _ _

set_option maxHeartbeats 1600000 in
theorem casts_base {M κ u n} (cv : ∀ a : Generic.window κ u n, Cvx (a.1 : Deg H).1) (k : Casts ((base S ⊤ m).mod (base S U m)) M κ u n η) : Casts ((U m).quot.twist S.o) M κ u n η := by
  obtain ⟨G, onto, comm, row⟩ := (plain c S m).exists_maps
  let D := Q.cone h c m
  have each (a : Deg H) (q : Cvx a.1) : ∃ j : (D.twist S.cv).module.obj a ≃ₗ[(Op (c.Λ m).L)ᵐᵒᵖ] D.module.obj (a + S.o), ∀ v, D.val (up S.cv q) (j v) = (D.twist S.cv).val q v :=
    ⟨(LinearEquiv.ofInjective _ ((D.twist S.cv).val_injective q)).trans ((LinearEquiv.ofEq _ _ (((D.twist S.cv).range_val q).trans (D.range_val (up S.cv q)).symm)).trans
      (LinearEquiv.ofInjective _ (D.val_injective (up S.cv q))).symm), fun _ => LinearEquiv.ofInjective_symm_apply (h := D.val_injective (up S.cv q)) ..⟩
  choose j val using each
  have mem (X : Generic.Part D.module) a q v : v ∈ (shift S.cv X).row a ↔ j a q v ∈ X.row _ := ((D.twist S.cv).val_injective q).mem_set_image.symm.trans
    ((congrArg₂ (· ∈ ·) (val a q v).symm (rowOf_shift S.cv (X := X) q)).to_iff.trans (D.val_injective _).mem_set_image)
  refine casts_onto (Generic.Shadow.comp (show Generic.Shadow _ (D.module.twist S.o) _ from ⟨fun a => ModuleCat.ofHom ((j a (cv a)).toLinearMap ∘ₗ G a (cv a)), fun a b x i => ModuleCat.hom_ext (LinearMap.ext fun v =>
    D.val_injective (up S.cv (cv b)) ?_)⟩) (.of ((RamanujanBound.GrMod.twistF _ _ S.o).map (U m).proj))) (fun a => ⟨(Submodule.mkQ_surjective _).comp ((j ..).surjective.comp (onto _ _)),
      (row _ (cv a)).trans (Submodule.ext fun _ => (mem ..).trans (Submodule.Quotient.mk_eq_zero _).symm), (row _ (cv a)).trans (Submodule.ext fun _ => mem ⊤ a (cv a) _)⟩) k
  exact (val ..).trans ((congrArg _ (comm (cv a) (cv b) i v)).trans ((val_act _ (cv a) (cv b) i _).trans
    ((val_act D (up S.cv (cv a)) _ (by rwa [add_sub_add_right_eq_sub]) _).trans (congrArg _ (val ..))).symm))

theorem bracket_near {D : Generic.Scale ℕ (𝕐.all.rich H)} {V : ℕ → Type} [∀ i, Ring (V i)] [∀ i, Algebra ℚ (V i)] [∀ i, RamanujanBound.BigLength (V i)] {M : Generic.Weak N D.𝒰 fun m => D.stage (V m) m}
    (ρ : M.FiniteModuleReading K) (ρ₀ : M.FiniteModuleReading (reach d)) (wide : reach d ≤ K) {X Y} {E : ∀ m, (D.stage (V m) m).Cx} (k : M.Steady X ∧ M.Steady Y ∧ M.KoszulHomologyLE Y X η) (pos : 0 < η)
    (deep : Robustness.Ranks.IsDeep D.𝒰 E) (near : ∀ᶠ m in D.𝒰, IsNear (D.κ m) (D.h m) K (ρ.mod Y X m) (E m) (N * η)) :
    ∀ᶠ m in D.𝒰, |D.bracket (R := V) 1 (ρ₀.mod Y X) - D.t (E m)| ≤ (5 * reach d ^ 2 * N + 1) * η := by
  have c := ρ.compare (D.extends_bracket V 1).toIsRank ρ₀ wide le_rfl k k pos (.of_forall fun _ => ⟨⟨fun _ => CategoryTheory.CategoryStruct.id _, by simp⟩, fun _ => .id _⟩)
  filter_upwards [Generic.abs_rank_sub (D.extends_bracket V 1) deep (near.mono fun _ k => k.less wide) pos] with m a
  simp only [Units.val_one, Int.cast_one, one_mul] at a
  rw [abs_le] at a c ⊢; constructor <;> linarith! only [a.1, a.2, c.1, c.2]

def Gives {L : ℕ → Robustness.Ranks.Stage d} {𝒰} {M : Generic.Weak N 𝒰 L} (ρ : M.FiniteModuleReading K) (good : ∀ i, (L i).Mod → (L i).Cx → Prop) : Prop :=
  ∀ ⦃X Y η⦄, M.Steady X → M.Steady Y → 0 < η → M.KoszulHomologyLE Y X η → ∃ Q : ∀ i, (L i).Cx, Robustness.Ranks.IsDeep 𝒰 Q ∧ ∀ᶠ i in 𝒰,
    (Casts ((Y i).mod (X i)) ((rowModuleFunctor _ _).obj (ρ.mod Y X i)) (L i).κ (L i).h K (N * η) ∧ IsNear (L i).κ (L i).h K (ρ.mod Y X i) (Q i) (N * η)) ∧ good i (ρ.mod Y X i) (Q i)

variable [Generic.HasStandard (𝕐.all.axes H)]

set_option maxHeartbeats 400000 in
theorem alike_two {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : RamanujanBound.Axes 𝒜 d}
    [Generic.HasStandard 𝔸] {A : Language.Rich 𝔸} {D : Generic.Scale ℕ A} {V V' : ℕ → Type} [x : ∀ i, Ring (V i)] [y : ∀ i, Algebra ℚ (V i)] [z : ∀ i, RamanujanBound.BigLength (V i)] [x' : ∀ i, Ring (V' i)]
    [y' : ∀ i, Algebra ℚ (V' i)] [z' : ∀ i, RamanujanBound.BigLength (V' i)] {M : Generic.Weak N D.𝒰 fun m => D.stage (V m) m} {M' : Generic.Weak N D.𝒰 fun m => D.stage (V' m) m}
    (ρ : M.FiniteModuleReading (reach d)) (ρ' : M'.FiniteModuleReading (reach d)) {X Y X' Y'} (k : M.Steady X ∧ M.Steady Y ∧ M.KoszulHomologyLE Y X η) (k' : M'.Steady X' ∧ M'.Steady Y' ∧ M'.KoszulHomologyLE Y' X' η) (pos : 0 < η)
    (same : ∀ m {α β : Type} [Fintype α] [Fintype β] (a : α → G) (b : β → G) s, (∀ i, a i ∈ Generic.window (D.κ m) (D.h m) (reach d)) →
      (∀ j, b j ∈ Generic.window (D.κ m) (D.h m) (reach d)) → (∀ i j, s i j ∈ 𝒜 (b j - a i)) →
      ∃ t ≠ ∞, ParametrisedFamilies.gauge _ (Generic.matrix ((Y m).mod (X m)) a b s).range ⊥ = t ∧ ParametrisedFamilies.gauge _ (Generic.matrix ((Y' m).mod (X' m)) a b s).range ⊥ = t) :
    |D.bracket (R := V') 1 (ρ'.mod Y' X') - D.bracket (R := V) 1 (ρ.mod Y X)| ≤ (Generic.Scale.slack d + 6 * reach d ^ 2) * N * η := by
  have key (T : Bool → ℕ → Type) (_ : ∀ b i, Ring (T b i)) (_ : ∀ b i, Algebra ℚ (T b i)) (_ : ∀ b i, RamanujanBound.BigLength (T b i)) W := D.alike (R := T) (N := N) (η := η) (M := W)
  let T : Bool → ℕ → Type := Bool.rec V V'
  let r : ∀ b i, Ring (T b i) := Bool.rec x x'
  let al : ∀ b i, @Algebra ℚ (T b i) _ (r b i).toSemiring := Bool.rec y y'; let bl : ∀ b i, @RamanujanBound.BigLength (T b i) (r b i) := Bool.rec z z'
  let W : ∀ b, Generic.Weak N D.𝒰 fun m => @Generic.Scale.stage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D (T b m) (r b m) (al b m) (bl b m) m :=
    fun | false => M | true => M'
  let u : ∀ b, (W b).Parts := fun | false => X | true => X'
  let v : ∀ b, (W b).Parts := fun | false => Y | true => Y'
  let w : ∀ b, (W b).FiniteModuleReading (reach d) := fun | false => ρ | true => ρ'
  have := key T r al bl W w (X := u) (Y := v) (c := fun _ _ => 1) (e := fun _ => η) (x := fun _ => 1)
    (Bool.rec ⟨k.1, k.2.1, pos, k.2.2⟩ ⟨k'.1, k'.2.1, pos, k'.2.2⟩) (fun _ => tendsto_const_nhds) (by simp) (.of_forall fun m _ _ _ _ a b s i =>
      (same m (a · |>.1) (b · |>.1) s (a · |>.2) (b · |>.2) i).imp fun _ => .imp_right fun e => Bool.rec ((one_mul _).trans e.1) ((one_mul _).trans e.2)) 1
  rwa [one_mul, one_mul] at this

set_option maxHeartbeats 1600000 in
theorem exists_rounding {J} (s : ℤˣ) (O : CellChoice f c) (T : IsAlong R p f Θ') (μ : O.StrongRankData K Θ'.D C l L ε Θ'.Φ) (ρ : (T.weak S O).FiniteModuleReading (K + 2 * d + 2)) (ρ₀ : (T.weak S O).FiniteModuleReading (reach d))
    (ρ₁ : ((T.ready.twist S.cv).weak c).FiniteModuleReading (reach d)) (ρ₂ : ((T.ready.twist S.cv).weak c).FiniteModuleReading J)
    {good} (tame : Gives ρ₂ good) (wide : reach d ≤ K + 2 * d + 2 ∧ reach d ≤ J) (pos : 0 < η) (ℓ0 : 0 ≤ ℓ) (l0 : 0 ≤ l)
    (ext : ∀ m, Lift.Extends F p (Z m) (U m)) (rows : ∀ᶠ m in Θ'.D.𝒰, (∀ j ∈ Icc 1 N', koszul Θ'.𝔹 ((⊤ : Generic.Part _).mod (U m)) (j • Θ'.𝔹.h + S.o) ≤ .ofReal η) ∧
      ∀ j ∈ Icc 1 K, (Rk ⊤ ((U m).row (j • Θ'.𝔹.h + S.o))).toReal ≤ ℓ) :
    ∃ (M : ∀ m, (Θ'.D.stage (Op (c.Λ m).L)ᵐᵒᵖ m).Mod) (E : ∀ m, (Θ'.D.stage (Op (c.Λ m).L)ᵐᵒᵖ m).Cx), (∀ᶠ m in Θ'.D.𝒰, good m (M m) (E m)) ∧ ∀ᶠ m in Θ'.D.𝒰,
      Casts ((U m).quot.twist S.o) ((rowModuleFunctor _ _).obj (M m)) (Θ'.D.κ m) (Θ'.D.h m) J (N' * η) ∧ IsNear (Θ'.D.κ m) (Θ'.D.h m) J (M m) (E m) (N' * η) ∧
      |μ.τ s (ρ.mod (part S O ⊤) (part S O U)) - l * ((s : ℤ) * Θ'.D.t (E m))| ≤
        L * (CellChoice.loss d K * (N' * η)) + C * (ε * ℓ) + l * (((Generic.Scale.slack d + 16 * reach d ^ 2) * N' + 2) * η) := by
  have old := And.intro (steady_base S T ext) (And.intro (steady_base (Z := (⊤ : c.Sub)) (U := ⊤) S T fun _ => extends_top)
    (show ((T.ready.twist S.cv).weak c).KoszulHomologyLE (base S ⊤) (base S U) η from rows.mono fun m l j i =>
      (Weak.Cone.koszul_eq (π := (· + S.o)) (fun _ _ => add_right_comm ..) ((zero_add S.o).symm ▸ S.cv) (moved_base S U m).gap (moved_base S U m).rank Θ'.𝔹
        (Weak.isConvex_of_ample Θ'.ample.1) (Products.Rough.convex_of (nef Θ' (j - 1)) (show j • Θ'.𝔹.h - _ = _ by rw [sub_nsmul _ (mem_Icc.1 i).1]; module))).trans_le (l.1 j i)))
  have new := And.intro (steady_part S O T ext) (And.intro (steady_part (Z := ⊤) (U := ⊤) S O T fun _ => extends_top) (flawed_part S O T (rows.mono fun _ => And.left)))
  obtain ⟨-, G, deep, near⟩ := μ.exists_complex (ℓ := ℓ) ((T.ready.twist S.cv).weak c) rfl (T.ready.twist S.cv).sound ((T.ready.twist S.cv).uniform O K) ρ
    (fun _ _ q => odd_part (Z := ⊤) (U := ⊤) S O extends_top q) new.1 new.2.1 pos ℓ0 new.2.2 (rows.mono fun m l j i =>
      (congrArg ENNReal.toReal ((gauge_eq ..).trans ((moved S O U ⊤ m).gap (nef Θ' j)))).trans_le (l.2 j i))
  obtain ⟨E, thick, both⟩ := tame old.1 old.2.1 pos old.2.2
  have close := both.mono fun _ => And.left
  have same := alike_two ρ₁ ρ₀ old new pos fun m _ _ _ _ a b s x y z =>
    have x i := ((T.ready.twist S.cv).weak c).nef_window m (x i); have y j := ((T.ready.twist S.cv).weak c).nef_window m (y j)
    ⟨_, rank_finite fun j => finite_mod _ _ (up S.cv (y j)),
    (gauge_eq ..).trans ((moved_base S U m).rank x y z), (gauge_eq ..).trans ((moved S O U ⊤ m).rank x y z)⟩
  refine ⟨_, E, both.mono fun _ => And.right, (close.and (near.and ((bracket_near ρ ρ₀ wide.1 new pos deep (near.mono fun _ k => k.1.2)).and
    (bracket_near ρ₂ ρ₁ wide.2 old pos thick (close.mono fun _ => And.right))))).mono fun m ⟨k, ⟨_, x⟩, y, z⟩ =>
      ⟨casts_base S (((T.ready.twist S.cv).weak c).nef_window m ·.2) k.1, k.2, ?_⟩⟩
  specialize x s
  refine (abs_sub_le ..).trans (add_le_add x ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg l0, ← mul_sub, abs_mul, abs_unit_intCast, one_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le ..).trans ((add_le_add ((abs_sub_comm ..).trans_le y) ((abs_sub_le ..).trans (add_le_add same z))).trans_eq (by ring))) l0

end FormsAsCovers.Summit.Prime.Rays
