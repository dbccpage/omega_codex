import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.LiftOfRounding

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Generic GenericFibreTheory.Rational
open Language.Thick (coh)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap)

variable {P R : Type} [Divisors P] [Ring R] [Algebra ℚ R] [BigLength R] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {z W h c : Deg H} {η v e : ℝ}

def Bounds.times {G : Type} (β : Bounds G) (x : ℝ) : Bounds G := ⟨(x * β.ω ·), by simpa using β.lim.const_mul x, β.size⟩

set_option maxHeartbeats 1600000 in
theorem rounds_ground {V : GrMod (Y.all.deg H) (ModuleCat.{0} R)} {M} {E : (Y.all.axes H).Mod R} (pz : 0 ≤ z.1) (pW : 0 ≤ W.1) (am : IsAmple (Y.all.rich H) h) :
    Casts (V.twist c) ((Transport.Frame.rowModuleFunctor _ _).obj M) (kind Y z W) h (reach d) η → Generic.IsNear (kind Y z W) h (reach d) M E η →
    Casts (((groundMap Y H).res V).twist c) ((Transport.Frame.rowModuleFunctor _ _).obj ((groundMap Y H).res M)) (kind X.self z W) h (reach d) η ∧
      Generic.IsNear (kind X.self z W) h (reach d) ((groundMap Y H).res M) ((groundProper Y).cx (Tests.Space.polar H).2 E) η := by
  rintro ⟨fin, f, error⟩ ⟨has, ⟨Z, x, y, roof⟩, reg⟩
  obtain ⟨i⟩ : Nonempty (coh 0 ((groundProper Y).cx (Tests.Space.polar H).2 E) ≅ (groundMap Y H).res (coh 0 E)) :=
    Far.Line.coh_direct ((groundProper Y).proper (Tests.Space.polar H).2).axes 0 E
  let res {M N : GrMod (Y.all.deg H) (Spaces R)} (f : M ⟶ N) : (groundMap Y H).res M ⟶ (groundMap Y H).res N := GrMod.homMk (f.app ·) fun _ _ _ k => by
    rw [GrMod.restrict_act _ _ (groundMap Y H).alg_mem _ k, GrMod.restrict_act _ _ (groundMap Y H).alg_mem _ k]; exact f.comm ..
  have inv {M : GrMod (Y.all.deg H) (Spaces R)} {a} (k : (kind Y z W).Inverts M a) : (kind X.self z W).Inverts ((groundMap Y H).res M) a := by
    rintro _ rfl
    rw [GrMod.restrict_act _ _ (groundMap Y H).alg_mem _ (by rw [sub_sub_cancel]; exact Form.mem _)]
    have := k _ rfl
    rw [← ground_form (f := .ground Y H)] at this; exact this
  have sub {a} : a ∈ window (kind X.self z W) h (reach d) → a ∈ window (kind Y z W) h (reach d) := by
    rintro ⟨n, m, e | ⟨_, rfl, e⟩⟩; exacts [⟨n, m, .inl e⟩, ⟨n, m, .inr ⟨_, rfl, e⟩⟩]
  refine And.intro ⟨fun m => fin (sub m), ⟨fun a => f.app ⟨a, sub a.2⟩, fun a b s m => ?_⟩, error⟩
    ⟨(groundProper Y).has_cx _ pz pW am.nef am has, NearCommonModule.iso i.symm ⟨_, res x, res y, fun n m => (roof n m).imp_left (.imp inv (.imp inv inv))⟩,
      fun n m => ((groundProper Y).irregularity_directImage ..).trans_le (reg n m)⟩
  exact (GrMod.restrict_act _ _ (groundMap Y H).alg_mem V (a := a + c) (b := b + c) (by simpa using m) =≫ _).trans ((f.comm ⟨a, sub a.2⟩ ⟨b, sub b.2⟩ ((groundMap Y H).alg_mem _ _ m)).trans
    (_ ≫= congrArg ((isFinite _).ι ⋙ Transport.Frame.points _).map (GrMod.restrict_act _ _ (groundMap Y H).alg_mem M m).symm))

set_option maxHeartbeats 400000 in
theorem Bounds.BoundedRoundingTestNear.over {β : Bounds (Deg H)} {V : GrMod (Y.all.deg H) (ModuleCat.{0} R)} {t : (X.self.all.axes H).Mod R → ℝ} (k : (β.times ((d + 1) * cost d d)).BoundedRoundingTestNear (kind X.self z W) h (((groundMap Y H).res V).twist c) t η v e)
    (pz : 0 ≤ z.1) (pW : 0 ≤ W.1) (am : IsAmple (Y.all.rich H) h) :
    β.BoundedRoundingTestNear (𝔸 := Y.all.axes H) (kind Y z W) h (V.twist c) (fun E => t ((groundProper Y).cx (Tests.Space.polar H).2 E)) η v e := by
  rintro M E cast near ⟨thin, size⟩
  obtain ⟨x, y⟩ := rounds_ground pz pW am cast near
  refine k x y ⟨fun θ m => ?_, size⟩
  · have := cost_twist_constant_pos d d
    exact (add_le_add ((groundProper Y).thinOf_directImage_le (Tests.Space.polar H).2 E (h := h) am.nef) (mul_le_mul_of_nonneg_left ((groundProper Y).size_directImage_le (Tests.Space.polar H).2 E (h := h) am.nef) m.1)).trans
      (.trans (by rw [mul_left_comm θ, ← mul_add]; rfl) (mul_le_mul_of_nonneg_left (thin θ m) (by positivity)))

end FormsAsCovers.Summit.Prime.Lift
