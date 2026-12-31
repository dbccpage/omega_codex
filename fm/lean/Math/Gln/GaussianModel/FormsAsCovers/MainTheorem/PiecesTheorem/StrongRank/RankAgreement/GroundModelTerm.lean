import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TermRays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GroundRingPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankPullback

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Model Model.Over Yoneda Tests.Filtration
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {o h z W Φ : Deg H}
local notation "𝐡" => Tests.Space.polar H

theorem exactOn_axes {K : Type} [OpField K] {n : Deg H → ℕ} {C : Weak.Cone K Y n} (reg : C.IsRegular) {𝔸 : RamanujanBound.Axes (Y.all.deg H) d} (same : Transport.Same (Y.all.axes H) 𝔸)
    (e : 𝔸.h = 𝐡) : Summit.Near.ExactOn (fun i a b => C.act a b (Y.all.value (𝔸.x i))) fun a => Mx.img (C.act a a 1) := fun g p c m z => by
  have ex := (Model.good_iff_exact (𝔸 := 𝔸) (M := C.module) (g := g)).1 (fun n => FormsAsCovers.Language.good_of_noZero same.1 same.2 (reg.good (e ▸ Summit.Near.ray_convex p n))) 0
  rw [zero_smul, add_zero] at ex
  obtain ⟨h, x, mem, cen, strong⟩ := 𝔸
  obtain rfl : h = 𝐡 := e
  have cv (T : Finset (Fin (d + 1))) := Summit.Near.ray_convex p T.card
  have val (v T) : C.val (cv T) (Model.koszul ⟨𝐡, x, mem, cen, strong⟩ C.module (g + ·.card • 𝐡) v T) =
      Summit.Near.koszulOf (fun i a b => C.act a b (Y.all.value (x i))) g (fun T => C.val (cv T) (v T)) T := by
    refine (congrArg _ (Model.koszul_apply ..)).trans ((map_sum ..).trans (.trans (Finset.sum_congr rfl fun i m => ?_) (Summit.Near.koszulOf_apply ..).symm))
    have : x i ∈ Y.all.deg H (g + T.card • 𝐡 - (g + (T.erase i).card • 𝐡)) := by rw [← Finset.card_erase_add_one m, succ_nsmul, ← add_assoc, add_sub_cancel_left]; exact mem i
    rw [C.act_eq this]; exact (map_zsmul ..).trans (congrArg _ (C.val_step _ _ (value_mem this) _))
  choose w q using fun T => (C.range_val (cv T)).ge (m T)
  obtain rfl := funext q
  obtain ⟨v, rfl⟩ := (ex w).1 (funext fun T => C.val_injective (cv T) ((val w T).trans ((congrFun z T).trans (map_zero _).symm)))
  exact ⟨fun T => C.val (cv T) (v T), fun T => (C.range_val (cv T)).le ⟨_, rfl⟩, funext fun T => (val v T).symm⟩

variable (Y) in
theorem exists_axes (𝔸 : RamanujanBound.Axes (X.self.all.deg H) d) [Transport.Same (X.self.all.axes H) 𝔸] (am : Transport.IsAmple (Y.all.rich H) 𝔸.h) :
    ∃ 𝔹, Transport.Same (Y.all.axes H) 𝔹 ∧ 𝔹.h = 𝔸.h ∧ ∀ i, Y.all.value (𝔹.x i) = Diagonal.PartialClassEmbedding.ground Y (X.self.all.value (𝔸.x i)) :=
  (Robustness.Values.exists_image (Diagonal.PartialClassEmbedding.isProper_ground Y H) 𝔸 am).imp fun _ => .imp_right <| .imp_right fun e i => by
    rw [e]; nth_rw 1 [← of_value (𝔸.mem i)]; rw [Tests.Filtration.Map.alg_of _ (value_mem (𝔸.mem i))]; exact value_of (Diagonal.PartialClassEmbedding.ground_mem Y (value_mem (𝔸.mem i)))

variable (Y) in
theorem Ends.Scalars.exists_image (𝔸 : Ends.Scalars X.self h) (am : Transport.IsAmple (Y.all.rich H) h) : ∃ 𝔹 : Ends.Scalars Y h, 𝔹.x = (rooted Y <| 𝔸.x ·) := by
  obtain ⟨𝔸, x, rfl, mem, cen⟩ := 𝔸
  obtain ⟨𝔹, _, deg, e⟩ := exists_axes Y 𝔸 am
  refine ⟨⟨𝔹, (rooted Y <| x ·), deg, (Diagonal.PartialClassEmbedding.ground_mem Y <| mem ·), funext fun i => Subtype.ext ((of_value (𝔹.mem i)).symm.trans ?_)⟩, rfl⟩
  rw [deg, e, show X.self.all.value (𝔸.x i) = x i from congr(X.self.all.value ($cen i).1).trans (value_of (mem i))]; rfl

variable {R Q : Inner Y H A}

theorem Inner.regular_under (reg : R.genericCone.IsRegular) : (R.under (.root Y)).genericCone.IsRegular := by
  have := Transport.Same.refl (𝔸 := X.self.all.axes H)
  obtain ⟨𝔸, same, deg, e⟩ := exists_axes Y (X.self.all.axes H) .polar
  have := exactOn_axes reg same deg
  simp only [e] at this
  exact (congrArg (Summit.Near.ExactOn _) (funext fun _ => congrArg Mx.img (R.under_one (.root Y)))).mpr this

theorem Inner.on_under {Z} (u : CompatibleModelChange Z Y) (c m a b) : (R.under u).on c m a b 1 = R.on c m a b 1 := congrArg (R.on c m a b) u.one

theorem Yoneda.Sites.Suits.under {s} {π : R.Poles s} {y β} (k : Sites.Suits z W Φ (rooted Y y) π β) (mem : y.1 ∈ X.self.all.sec ↑(Φ - z)) :
    Sites.Suits z W Φ y (π.under (.root Y)) β := by
  refine ⟨k.pos, k.thick.under _, Inner.regular_under k.regular, ⟨⟨X.self.sec_le (sub_le_self _ k.unit.2) mem, _, k.pole.1, rfl⟩, k.pole.2⟩,
    ⟨⟨X.self.all.one k.unit.2, _, k.unit.1, (map_one _).symm⟩, k.unit.2⟩, ⟨mem, _, k.rest, rfl⟩, ⟨k.dom.1, k.dom.2⟩, k.nonneg,
    fun c m _ p q => (Inner.on_under ..).trans (k.kills c m p q), fun p q N => (k.bounded p q N).imp fun _ l k x m => by rw [Inner.under_one]; exact l k x m,
    fun c _ _ p q N K _ e => (k.uniform c p q N K e).mono fun _ k => k.mono fun m k x i u eq => ?_⟩
  rw [Inner.under_one, Inner.under_one]; exact (k x i u eq).imp_right fun l s j unit => l _ ((CompatibleModelChange.root Y).joins j) ((CompatibleModelChange.root Y).isUnit unit)

def Inner.Map.under (π : R.Map Q) {Z} (u : CompatibleModelChange Z Y) : (R.under u).Map (Q.under u) :=
  { π with comm := fun j => π.comm (u.joins j), one := fun p => by rw [Inner.under_one]; exact π.one p }

theorem koszulBlocks_map {C D ν : Type} [CommRing C] [CommRing D] [Fintype ν] [DecidableEq ν] {k} (f : C →+* D) (x : ν → Fin k → C) (a b) :
    koszulBlocks (f <| x · ·) a b = f (koszulBlocks x a b) := by
  simp [koszulBlocks, Matrix.blockDiagonal_apply, RamanujanBound.Koszul.d_apply, Pi.single_apply, apply_ite f]

namespace Term
variable {M : Y.Mod H} {Z : Products.GradedSubmodules M} {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {Ξ : Exchange Y.C F} {T : NearSectionPair H Ξ} {N : Sites T A} {ω : Windows} {n : ℕ}
  {V : Piece N Z ω o h n} {j : Y.C →ₒ B.E} (𝔸 : Ends.Scalars X.self (ω.step • h))

abbrev Windows.root (k : ω.Idx) : Prime.Window X.self H d :=
  ⟨ω.stride k • h, fun i => X.self.all.of (ω.stride k • h) (Sum.elim (fun _ => 𝔸.x) 1 k i).1, fun _ => of_mem ..⟩

set_option maxHeartbeats 1600000 in
theorem RegularPieceModule.exists_under (Λ : RegularPieceModule V j) [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (c : B.Cell tripleUltrafilter) {p : V.inner.Poles N.splits}
    (poles : ∀ {u y}, (Λ.inner.allPoles N.splits).Mem u y → IsUnit y.1 → (∃ m : ℕ, X.Effective ↑(T.deg (m, m) - u)) → p.Mem u y) {m} [NeZero m] {Θ : Strong.Ray X.self H m}
    (axes : Θ.𝔹 = 𝔸.𝔸) (image : V.axes.x = (rooted Y <| 𝔸.x ·)) (suit : Sites.IsSuited Θ.z Θ.W Θ.Φ Λ.R Θ.β) (pole : (Λ.inner.allPoles N.splits).Mem (Θ.Φ - Θ.z) (rooted Y Θ.y))
    (cv : Cvx h.1) {k w : ℕ} (rows : ∀ m ∈ Finset.Icc 1 w, ∃ i, ω.start i = m * ω.step + k) : letI u := CompatibleModelChange.root Y
    ∃ S : Inner.Folding.Term (𝔸 := Windows.root 𝔸) (g := (ω.first · • h)) (V.G.under u) (p.under u) (Λ.inner.under u) (j.comp u.j) Θ w,
      (S.tuple.ops ⊆ (V.plain p).ops ∧ S.tuple.d = (V.plain p).d) ∧ S.o = k • h ∧ S.π = Λ.π.under u := by
  have all := suit.suits Λ.regular c pole
  have low {u : Deg H} (l : u.1 ≤ Θ.Φ.1) : ∃ m : ℕ, X.Effective ↑(T.deg (m, m) - u) := suit.base.imp fun r e => by
    rw [show ((r, r) : ℝ × ℝ) = r • 1 by simp [Prod.ext_iff], map_nsmul]; exact e.mono (sub_le_sub_left l _)
  have unit := (Θ.mem.1.map (rooted Y)).map (Subring.subtype _)
  have sound : Λ.inner.IsSound j := ⟨Λ.bed.big, Λ.bed.thick, Λ.based, 1, zero_le_one, fun a k => by
    rw [one_mul, show Λ.inner.length a = _ from (Sites.rk_one Λ.R k).trans ((Sites.on_one Λ.R c 0 k).symm.trans (Sites.size_eq c 0 Λ.R k))]
    exact (Nat.cast_le.2 (Λ.bed.few k)).trans (Nat.ceil_lt_add_one (Mx.rk_nonneg _)).le⟩
  refine ⟨⟨Sum.elim (fun _ => 𝔸.x) 1, fun k i => value_of (by cases k; exacts [𝔸.mem i, X.self.all.one (zero_nsmul h).ge]), k • h, (convex P).Convex.nsmul_mem cv k, fun m i => ?_,
    ⟨⟨Θ.pole.mem, _, poles all.pole.1 unit (low le_rfl), rfl⟩, ⟨X.self.all.one Θ.le.1, _, poles all.unit.1 isUnit_one (low Θ.le.2), (map_one _).symm⟩, Θ.mem.2, _,
      poles pole unit (low (sub_le_self _ Θ.le.1)), rfl⟩, ⟨.inr ⟨Y, Λ.inner, _, j, _, _, rfl, rfl, sound, all⟩, _, all.under Θ.mem.2⟩, Λ.π.under _, rfl,
    fun c m _ q => (congrArg Mx.rk (Inner.on_under ..)).trans_le (Λ.full c m q)⟩, ⟨V.G.ops_under _ p, ?_⟩, rfl, rfl⟩
  · obtain ⟨i, e⟩ := rows m i
    rw [axes]
    exact ⟨.inl i, by rw [𝔸.deg, smul_smul, ← add_nsmul, ← e]; rfl, (Prime.Window.mk.injEq ..).mpr ⟨𝔸.deg.symm, funext fun j => congr(($𝔸.cen j).1).symm⟩⟩
  have e : V.x = fun k i => rooted Y (Sum.elim (fun _ => 𝔸.x) 1 k i) := funext (Sum.rec (fun _ => image) fun _ => funext fun _ => (map_one _).symm)
  have key (a b) : koszulBlocks V.x a b = rooted Y (koszulBlocks (Sum.elim (fun _ => 𝔸.x) 1) a b) := by
    rw [e]; exact koszulBlocks_map ..
  refine congrArg (fun s => (V.G.U * V.inner.block (ω.deg d h) s * V.G.V) () ()) (a₁ := fun a b _ => (rooted Y (koszulBlocks (Sum.elim (fun _ => 𝔸.x) 1) a b)).1)
    (funext₃ fun a b _ => congrArg Subtype.val (key a b).symm)

end FormsAsCovers.Summit.Prime.Term
