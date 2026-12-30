import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.GenericKernelFibre
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.ConeIrregularity

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding.AdaptedToRay
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open FormsAsCovers.Summit.Prime.Inner.Folding.Term
open Generic (gap koszul)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P K₁ : Type} [OpField K₁] [Limit.Divisors P] {d N K : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter}
  {R : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)]
  [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (S : AdaptedToRay R h f Θ) {c : B.Cell tripleUltrafilter} (O : CellChoice f c) {T : Set Site} {Λ : SheafLayout (B.rows ∪ T) ∅ (R.twist S.cv)}
  {φ : K₁ →+* Op A.L} {M : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} K₁ᵐᵒᵖ)} (base : Strong.Base ((R.twist S.cv).acts h Λ.J) M (A.ι.toRingHom.comp φ)) {X Y : Generic.Part M}

variable {Q : Inner 𝕐 H A} (π : R.Map Q) {p : Q.Poles h} (poles : ∀ (r : R.Poles h) {u y}, r.Mem u y → p.Mem u y)

include poles in
theorem keeps_ker (δ : Descent (R.twist S.cv) Λ.J φ) : δ.ρ.Keeps Θ.pole (δ.part fun b => (Mx.lin (π.app (b + S.o))).ker) := by
  obtain ⟨r, suit⟩ := S.ready.suit
  have key {a b u : Deg H} {y v} (k : p.Mem u y) (q : Cvx a.1) (e : b = a + u) (l : π.app b *ᵥ (R.act a b fun _ => y.1) *ᵥ v = 0) : π.app a *ᵥ v = 0 := by
    subst e
    obtain ⟨W, -, inv, -⟩ := p.inv k q
    rw [mulVec_mulVec, π.comm (Poles.joins k q)] at l
    rw [← π.one q, π.comm (.one q), ← inv, Matrix.mul_assoc, ← mulVec_mulVec, l, mulVec_zero]
  exact δ.keeps_part fun b w v q l => key (a := b + S.o) (Poles.pow (poles r suit.pole.1) w) (q.add S.cv) (add_right_comm b _ S.o) l

include poles in
theorem steady_cut (site : Q.site = R.site) (full : ∀ m {a : Deg H}, Cvx a.1 → Mx.rk (Q.on c m a a 1) ≤ Mx.rk ((π.app a).map (c.loc m <| A.ι ·))) :
    (S.weak O).Steady (S.cut O π site full false) := fun m z n a (q : Cvx a.1) => by
  obtain ⟨t, suit⟩ := S.ready.suit
  obtain ⟨y, k, e⟩ := (suit.units m z n).1
  replace k := poles t k
  have r : Cvx (a + z.g : Deg H).1 := q.add (p.isConvex k)
  have mem (a : Deg H) : z.x ∈ 𝕐.all.deg H (a + z.g - a) := by rw [add_sub_cancel_left]; exact z.mem
  have act a : (Q.module h c m).act a (a + z.g) z.x = ModuleCat.ofHom ((Q.cone h c m).step (Model.Over.mem_step (p.sec k) a)) := by
    rw [(Q.cone h c m).act_eq (mem a)]; simp only [e]
  have := (((Q.cone h c m).twist S.cv).map (O.φ m)).isLat q
  refine (π.onto (h := h) S.cv c m (O.φ m) site (full m)).steady (X := ⊥) q r (mem a) (((S.weak O).weak m).unit q z n rfl).2
    (LinearMap.ker_eq_bot.1 (le_bot_iff.1 (saturated_bot ?_))) (Submodule.map_bot _)
  rw [ker_map _ _ q r (mem a), ker_twist _ _ q r (mem a), add_right_comm, act]; exact Rk.eq_zero (LinearMap.ker_eq_bot.2 (Poles.bijective c m k _).1).le

theorem mem_up_ker {φ : K₁ →ₒ Op A.L} (δ : Descent (R.twist S.cv) Λ.J φ.toRingHom) (entries : ∀ b : Deg H, Cvx b.1 → ∀ i j, π.app b i j ∈ Set.range φ) {b : Deg H} (q : Cvx b.1) (v) :
    v ∈ ((δ.base h).up ((R.twist S.cv).farChart h Λ.J) (δ.part fun b => (Mx.lin (π.app (b + S.o))).ker)).row b ↔
      (π.app (b + S.o)).map A.ι *ᵥ ((R.twist S.cv).farChart h Λ.J).ι q v = 0 := by
  have rows (v) : v ∈ (δ.part fun b => (Mx.lin (π.app (b + S.o))).ker).row b ↔ π.app (b + S.o) *ᵥ φ ∘ δ.C.val q v = 0 :=
    δ.mem_part (Z := fun b => (Mx.lin (π.app (b + S.o))).ker) (fun {a b s} i v (l : π.app _ *ᵥ v = 0) => (mulVec_mulVec ..).trans <| (congrArg (· *ᵥ v)
      (π.comm (Joins.twist (a := a) (b := b) (s := (moveHom Λ.J <| s ·)) ⟨i.1, i.2, (Inner.move_mem Λ.J <| i.3 ·)⟩ S.cv))).trans (by simp only [← mulVec_mulVec, l, mulVec_zero])) q
  generalize δ.part (fun b => (Mx.lin (π.app (b + S.o))).ker) = X at rows ⊢
  obtain ⟨T, e⟩ : ∃ T : Matrix _ _ _, T.map φ = π.app (b + S.o) := by choose T e using entries (b + S.o) (q.add S.cv); exact ⟨T, Matrix.ext e⟩
  rw [← e]
  refine mem_coneRows (C := δ.C) (e := A.ι.toRingHom.comp φ.toRingHom) (X := X) (T := T) ((R.twist S.cv).farChart h Λ.J) _ q (fun v => ?_) v
  rw [rows, ← e, ← φ.injective.comp_left.eq_iff (a := T *ᵥ _)]; exact Eq.congr (funext (φ.toRingHom.map_mulVec _ _)).symm (by simp)

theorem move_coef (Θ : Ray 𝕐 H N) (J) (U V) : moveHom J (𝕐.all.value (RamanujanBound.Koszul.coef Θ.𝔹.cen U V).1) = 𝕐.all.value (RamanujanBound.Koszul.coef Θ.𝔹.cen U V).1 := by
  rw [RamanujanBound.Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨z, e⟩ := Θ.central i
  split_ifs
  · rw [AddSubgroupClass.coe_zsmul, map_zsmul, map_zsmul, show 𝕐.all.value (Θ.𝔹.cen i).1 = z from e, Inner.move_central (J := J) z.2]
  rw [ZeroMemClass.coe_zero, _root_.map_zero, _root_.map_zero]

set_option maxHeartbeats 800000 in
theorem koszul_ker {φ : K₁ →ₒ Op A.L} (δ : Descent (R.twist S.cv) Λ.J φ.toRingHom) (entries : ∀ b : Deg H, Cvx b.1 → ∀ i j, π.app b i j ∈ Set.range φ)
    (onto : ∀ a : Deg H, Cvx a.1 → Mx.rk (Q.act a a 1) ≤ Mx.rk (π.app a)) {t : ℕ} (one : 1 ≤ t) {η} (round : Interior.IsRound Q Θ.𝔹.h (t • Θ.𝔹.h + S.o) η) :
    koszul Θ.𝔹 (Generic.Part.mod ⊤ (δ.part fun b => (Mx.lin (π.app (b + S.o))).ker)) (t • Θ.𝔹.h) ≤ .ofReal ((d + 2) * η) := by
  have ch := Weak.isConvex_of_ample Θ.ample.1
  have below : Cvx (t • Θ.𝔹.h - Θ.𝔹.h).1 := by simpa only [one_nsmul] using! Robustness.Ranks.nef_sub (A := 𝕐.all.rich H) (h := Θ.𝔹.h) ch one
  have rows {b : Deg H} (q : Cvx b.1) := S.mem_up_ker π δ entries q
  generalize δ.part (fun b => (Mx.lin (π.app (b + S.o))).ker) = X at rows ⊢
  obtain ⟨G, app⟩ : ∃ G : ((R.twist S.cv).farCone Λ.J).Onto ((Q.twist S.cv).farCone Λ.J), ∀ a, G.app a = (π.app (a + S.o)).map A.ι := by
    refine ⟨⟨fun a => (π.app (a + S.o)).map A.ι, fun {a b s} p q m => ?_, fun {a} p => ?_⟩, fun _ => rfl⟩
    · exact (Matrix.map_mul (f := A.ι.toRingHom)).symm.trans ((congrArg (Matrix.map · A.ι.toRingHom)
        (π.comm (Joins.twist (a := a) (b := b) (s := fun _ => moveHom Λ.J s) ⟨p, q, fun _ => Inner.move_mem Λ.J m⟩ S.cv))).trans Matrix.map_mul)
    change Mx.rk ((Q.act (a + S.o) (a + S.o) fun _ => moveHom Λ.J 1).map A.ι) ≤
      Mx.rk ((π.app (a + S.o)).map A.ι.toRingHom * (R.act (a + S.o) (a + S.o) fun _ => moveHom Λ.J 1).map A.ι.toRingHom)
    rw [RingHom.map_one, ← Matrix.map_mul, ← Pi.one_def, π.one (a := a + S.o) (p.add S.cv)]
    exact (Mx.rk_map (φ := A.ι) A.ι.rank_map _).trans_le ((onto (a + S.o) (p.add S.cv)).trans (Mx.rk_map (φ := A.ι) A.ι.rank_map _).ge)
  have same {a : Deg H} (q : Cvx a.1) :
      Matches (𝕐 := 𝕐) ((δ.base h).up ((R.twist S.cv).farChart h Λ.J) ⊤) ((δ.base h).up ((R.twist S.cv).farChart h Λ.J) X) (G.pull ⊤) (G.pull ⊥) a := by
    have x : ((δ.base h).up ((R.twist S.cv).farChart h Λ.J) X).row a = (G.pull ⊥).row a := Submodule.ext fun v => (rows q v).trans (by
      rw [G.row_pull q, ← app]; change _ ↔ _ ∈ Submodule.map _ ⊥; rw [Submodule.map_bot]; rfl)
    have y : ((δ.base h).up ((R.twist S.cv).farChart h Λ.J) ⊤).row a = (G.pull ⊤).row a := let ⟨_, _, _, e⟩ := G.exists_maps; .trans (eq_top_iff.2 fun v _ =>
      (mem_coneBase (C := δ.C) (e := A.ι.toRingHom.comp φ.toRingHom) (X := ⊤) (T := 0) ((R.twist S.cv).farChart h Λ.J) _ q (fun _ => iff_of_true trivial (by simp)) v).2 (by simp)) (e ⊤ q).symm
    rw [Matches, x, y]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  refine (((δ.base h).same (J := (R.twist S.cv).farChart h Λ.J) (Acts.Gives.full _)).2 ch below).ge.trans ?_
  refine (koszul_matches (C := (R.twist S.cv).farCone Λ.J) Θ.𝔹 fun j _ => by rw [← add_smul]; exact ⟨nef Θ (t + j), same (nef Θ (t + j))⟩).trans_le ?_
  refine le_of_eq_of_le (b := koszul Θ.𝔹 ((⊤ : Generic.Part ((Q.twist S.cv).farCone Λ.J).module).mod ⊥) (t • Θ.𝔹.h)) ?_ ((Lift.koszul_all ..).trans (Lift.koszul_cone _ _ (nef Θ t) ch ?_))
  · have := FormsAsCovers.Summit.Weak.Cone.koszul_congr (G.same (Y := ⊤) (X := ⊥)) Θ.𝔹 ch below
    first | exact this | exact this.symm
  have : Transport.Same (𝕐.all.axes H) Θ.𝔹 := Transport.IsAmple.same (A := 𝕐.all.rich H) Θ.ample.1 (by simpa only [pow_one] using Θ.zero 1)
  have key (b b' : Finset (Fin (d + 1)) → Deg H) (e : b = b') (s : Finset (Fin (d + 1)) → Finset (Fin (d + 1)) → 𝕐.Ring) (fixed : ∀ T U, moveHom Λ.J (s T U) = s T U) :
      ∑ U, Mx.rk ((Q.act (b U) (b U) fun _ => moveHom Λ.J 1).map A.ι) - 2 * Mx.rk ((Lift.tiles fun T U => Q.act (b T) (b U) fun _ => moveHom Λ.J (s T U)).map A.ι) =
        ∑ U, Mx.rk (Q.act (b' U) (b' U) 1) - 2 * Mx.rk (Lift.tiles fun T U => Q.act (b' T) (b' U) fun _ => s T U) := by
    subst e; simp only [Mx.rk_map (φ := A.ι) A.ι.rank_map, fixed, RingHom.map_one, ← Pi.one_def]
  exact (key (t • Θ.𝔹.h + #· • Θ.𝔹.h + S.o) (t • Θ.𝔹.h + S.o + #· • Θ.𝔹.h) (funext fun _ => add_right_comm ..) _ fun T U => move_coef Θ Λ.J U T).trans_le (round Θ.𝔹 rfl)

end FormsAsCovers.Summit.Prime.Inner.Folding.AdaptedToRay
