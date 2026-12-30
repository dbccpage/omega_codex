import Gln.GaussianModel.RankTwo.Points.Grid.Action.IntegralMatrices
import Gln.GaussianModel.RankTwo.Points.Grid.Action.KroneckerProduct
import Gln.GaussianModel.RankTwo.Points.Grid.Frames
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull
import Gln.GaussianModel.Foundations.Laurent.RichFields.Basic

noncomputable section
namespace RankTwoForms.Points.Grid.Action
open GaussianFoundations Maass Planes ValuedField Component Filter Topology TensorProduct
open GaussianFoundations.Laurent (Op)
open GaussianFoundations.Motives (Qbar)
open Module (finrank End Basis)
open Rows (IntegralAtPrime)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : RayPrime}

theorem exists_int (k : ℕ) (x : LocalRingAtPrime p) : ∃ (m : ℤ) (c : _), |m| ≤ (p : ℕ) ^ k ∧ x = m + (p : ℕ) ^ k * c ∧ (x = 0 → m = 0) := by
  by_cases z : x = 0
  · exact ⟨0, 0, by simp [z]⟩
  obtain ⟨m, l, c, e⟩ := LocalRingAtPrime.exists_nat k x
  exact ⟨m, c, mod_cast l.le, by rw [← e]; simp, (z · |>.elim)⟩

theorem ints_of_admissible {x : τ → LocalRingAtPrime p} (h : Adm fun n => LocalRingAtPrime.toQbar p (x n)) : IntegralAtPrime W p fun n => LocalRingAtPrime.toQbar p (x n) := by
  refine ⟨h, fun z o c l => .of_forall fun n => le_trans ?_ (Real.exp_le_exp.2 (mul_nonneg l.le (by simp))), fun _ => ⟨0, by simp⟩⟩
  obtain ⟨y, d, e⟩ := LocalRingAtPrime.exists_toQbar (x n)
  exact (W.abs_le_exp ..).2 fun _ => e ▸ Rows.size_emb_nonpos o d

theorem trace_idem {R V : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    {a : End R V} (h : a * a = a) : a.trace R V = finrank R a.range := (LinearMap.IsIdempotentElem.isProj_range a h).trace

variable [Sheaves L] [Places L] {F : Far W}

theorem tendsto_base {f : F.I × τ → ℝ} {g : F.I → ℝ} {c} (h : ∀ i, Tendsto (fun n => f (i, n)) τ.𝒰 (𝓝 (g i))) (k : Tendsto g F.𝒰 (𝓝 c)) :
    Tendsto f (base F).𝒱 (𝓝 c) := fun _ m => (k.eventually (eventually_mem_nhds_iff.2 m)).mono fun i m => h i m

variable {V V' : F.I × τ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module (LocalRingAtPrime (F.p j.1)) (V j)] [∀ j, AddCommGroup (V' j)] [∀ j, Module (LocalRingAtPrime (F.p j.1)) (V' j)]
  {S S' : Set Site}

variable (F V S) in
structure Model where
  Q : F.I → Width τ
  frame (i) : Frame W (Q i)
  sites (i) : (frame i).sites = S
  basis (j) : Basis (Fin (Q j.1 j.2)) (LocalRingAtPrime (F.p j.1)) (V j)

variable (F V) in
abbrev powers (k : F.I × τ → ℕ) (j) : End (LocalRingAtPrime (F.p j.1)) (V j) := ((F.p j.1 : ℕ) : LocalRingAtPrime (F.p j.1)) ^ k j • 1

theorem powers_eq {k m : F.I × τ → ℕ} {j} (l : k j ≤ m j) : powers F V m j = (powers F V k * powers F V fun j => m j - k j) j := by
  simp [powers, smul_smul, ← pow_add, l]

variable (F V) in
abbrev huge := powers F V fun j => F.p j.1 * τ.N j.2

namespace Model
variable (X : Model F V S) {a b : ∀ j : F.I × τ, End (LocalRingAtPrime (F.p j.1)) (V j)} {f g : Op F.K}

def mat (i n) : (∀ j : F.I × τ, End (LocalRingAtPrime (F.p j.1)) (V j)) →+* Matrix (Fin (X.Q i n)) (Fin (X.Q i n)) Qbar :=
  (fun j : F.I × τ => (LocalRingAtPrime.toQbar (F.p j.1)).mapMatrix.comp <| (LinearMap.toMatrixAlgEquiv (X.basis j)).toRingEquiv.toRingHom.comp <|
    Pi.evalRingHom (fun j : F.I × τ => End (LocalRingAtPrime (F.p j.1)) (V j)) j) (i, n)

def coords (a : ∀ j : F.I × τ, End (LocalRingAtPrime (F.p j.1)) (V j)) (j) := (a j).toMatrix (X.basis j) (X.basis j)

theorem mat_apply (i n a) : X.mat i n a = (X.coords a (i, n)).map (LocalRingAtPrime.toQbar (F.p i)) := rfl

theorem mat_powers (i n k) : X.mat i n (powers F V k) = ((F.p i : ℕ) : Qbar) ^ k (i, n) • 1 := by
  have e (j) : X.coords (powers F V k) j = ((F.p j.1 : ℕ) : LocalRingAtPrime (F.p j.1)) ^ k j • 1 := by simp [coords]
  ext; simp [mat_apply, e, Matrix.one_apply, apply_ite (LocalRingAtPrime.toQbar _)]

variable (a) in
def Small : Prop := ∀ i, Entries Adm fun n => X.mat i n a

variable (a f) in
structure Gives : Prop where
  small : X.Small a
  converges : Converges F.limit (fun i => (X.frame i).act fun n => X.mat i n a) f

theorem small_powers {k : F.I × τ → ℕ} (h : ∀ i, Short fun n => k (i, n)) : X.Small (powers F V k) := fun i => by simp only [mat_powers]; exact .scalar (Adm.pow _ (h i))

theorem exists_small (a : ∀ j : F.I × τ, End (LocalRingAtPrime (F.p j.1)) (V j)) : ∃ b c, X.Small b ∧ a = b + huge F V * c ∧ ∀ j, a j = 0 → b j = 0 := by
  choose m c l e z using fun j u v => exists_int (F.p j.1 * τ.N j.2) ((a j).toMatrix (X.basis j) (X.basis j) u v)
  refine ⟨fun j => Matrix.toLin (X.basis j) (X.basis j) (.of (m j · ·)), fun j => Matrix.toLin (X.basis j) (X.basis j) (.of (c j)), fun i => ?_,
    funext fun j => (LinearMap.toMatrix (X.basis j) (X.basis j)).injective (by ext; simp [e]), fun j h => ?_⟩
  · refine .of_fun (fun _ (k : ℤ) => k) (fun n k => |k| ≤ (F.p i : ℕ) ^ (F.p i * τ.N n)) (.of_forall fun n u v => ⟨_, l (i, n) u v, by simp [mat_apply, coords]⟩)
      fun k h => .int (C := Real.log (F.p i : ℕ) * (F.p i : ℕ)) (h.mono fun n h => ?_)
    rw [mul_assoc, ← Real.rpow_def_of_pos (mod_cast (F.p i).2.pos)]; exact mod_cast h
  · rw [LinearEquiv.map_eq_zero_iff]; ext; simp [z, h]

variable {X}

theorem Small.exists_gives (h : X.Small a) : ∃ f, X.Gives a f ∧ opImage f (ball 0) ≤ ball 0 := by
  obtain ⟨f, c, e⟩ := exists_converges F X.frame X.sites (a := fun i n => X.mat i n a) fun i x m => by
    obtain ⟨y, e⟩ := (m.mono fun n ⟨_, _, e⟩ => (⟨_, e⟩ : ∃ y, LocalRingAtPrime.toQbar (F.p i) y = x n)).choice
    exact SumClosed.congr (ints_of_admissible ((h i m).congr (e.mono fun _ => .symm))) e
  exact ⟨f, ⟨h, c⟩, e ▸ map_le_ball _ (lat_le_ball _)⟩

namespace Gives

theorem one : X.Gives 1 1 := ⟨fun _ => by simp, by simpa [Acts.act_one] using Converges.one⟩

theorem add (h : X.Gives a f) (k : X.Gives b g) : X.Gives (a + b) (f + g) :=
  ⟨fun i => by simpa using (h.1 i).add (k.1 i), by simpa [Acts.act_add _ (h.1 _) (k.1 _)] using h.2.add k.2⟩

theorem mul (h : X.Gives a f) (k : X.Gives b g) : X.Gives (a * b) (f * g) :=
  ⟨fun i => by simpa using (h.1 i).mul (k.1 i) (Space.block (X.Q i)).poly, by simpa [Acts.act_mul _ (h.1 _) (k.1 _)] using h.2.mul k.2⟩

theorem unique (h : X.Gives a f) (k : X.Gives b g) (e : ∀ᶠ i in F.𝒰, ∀ᶠ n in τ.𝒰, a (i, n) = b (i, n)) : f = g :=
  h.2.unique k.2 (e.mono fun i e => Acts.act_congr _ (h.1 i) (e.mono fun _ e => by simp only [mat_apply, coords, e]))

theorem exists_scalar {w : ℝ} (z : 0 ≤ w) : ∃ f, X.Gives (powers F V ((base F).nat w)) f ∧ opImage f (ball 0) = ball w :=
  let ⟨f, h, _⟩ := (X.small_powers (k := (base F).nat w) fun _ => .of_ratio ((Width.N τ).ratio_floor z)).exists_gives
  ⟨f, h, image_scalar F X.frame X.sites z (by simpa only [mat_powers, Base.nat] using h.2)⟩

protected theorem huge : X.Gives (huge F V) 0 := by
  have s (i) : Short fun n => (F.p i : ℕ) * τ.N n := ⟨F.p i, by simp⟩
  obtain ⟨f, h, l⟩ := (X.small_powers (k := fun j => F.p j.1 * τ.N j.2) s).exists_gives
  have : opImage f (ball 0) ≤ ⊥ := le_of_forall_le_sup_ball fun w => by
    obtain ⟨g, k, e⟩ := exists_scalar (X := X) (abs_nonneg w)
    obtain ⟨r, q, l⟩ := (X.small_powers (k := fun j => F.p j.1 * τ.N j.2 - (base F).nat |w| j) fun i => (s i).mono (by simp)).exists_gives
    rw [h.unique (k.mul q), opImage_mul]
    · grw [l, e, ← le_abs_self]; simp
    filter_upwards [F.tendsto.eventually_ge_atTop ⌈|w|⌉₊] with i l
    exact .of_forall fun n => powers_eq (Nat.floor_le_of_le (by push_cast; gcongr; exact Nat.ceil_le.1 l))
  have : f.range = ⊥ := by simpa [opImage, Op.range, Lin.Sub.relImage_top] using span_eq_bot.2 (bot_unique this)
  convert h; symm; ext x; exact congrFun (Lin.Sub.mem_bot.1 (this ▸ Op.mem_range.2 ⟨x, rfl⟩ : (fun _ => f x) ∈ _)) ()

end Gives

variable (X)

theorem exists_hom : ∃ φ : (∀ j : F.I × τ, End (LocalRingAtPrime (F.p j.1)) (V j)) →+* Op F.K, ∀ a f, X.Gives a f → φ a = f := by
  have (a : _) : ∃ f, ∀ b c g, X.Gives b g → a = b + huge F V * c → f = g := by
    obtain ⟨b, c, s, rfl, -⟩ := X.exists_small a
    obtain ⟨f, h, -⟩ := s.exists_gives
    refine ⟨f, fun b' c' g k e => ?_⟩
    have e : b' = b + huge F V * (c - c') := by rw [mul_sub, ← add_sub_assoc, e, add_sub_cancel_right]
    obtain ⟨r, q, -⟩ := Small.exists_gives (X := X) (a := c - c') fun i => (((k.1 i).sub (s i)).smul
      (.pow ((F.p i : ℕ) : Qbar)⁻¹ (n := fun n => F.p i * τ.N n) ⟨F.p i, by simp⟩)).congr <| .of_forall fun n => by
        simp only [e, map_add, map_mul, huge, mat_powers]; simp [(F.p i).2.ne_zero]
    simpa using (h.add (Gives.huge.mul q)).unique k (by simp only [← e, eventually_true])
  choose φ e using this
  have k (a f) (h : X.Gives a f) := e a a 0 f h (by simp)
  have t (a) : ∃ b c, X.Gives b (φ a) ∧ a = b + huge F V * c :=
    let ⟨b, c, s, q, _⟩ := X.exists_small a; let ⟨f, h, _⟩ := s.exists_gives; ⟨b, c, e a b c f h q ▸ h, q⟩
  choose b c h q using t
  refine ⟨.mk' ⟨⟨φ, k _ _ .one⟩, fun x y => e _ _ (c x * y + b x * c y) _ ((h x).mul (h y)) ?_⟩ fun x y => e _ _ (c x + c y) _ ((h x).add (h y)) ?_, k⟩
  · have : huge F V * b x = b x * huge F V := by ext1; simp
    linear_combination (norm := noncomm_ring) q x * y + b x * q y - this * c y
  · linear_combination (norm := noncomm_ring) q x + q y

@[irreducible] def hom : (∀ j : F.I × τ, End (LocalRingAtPrime (F.p j.1)) (V j)) →+* Op F.K := X.exists_hom.choose

variable {X} in
theorem Gives.hom_eq (h : X.Gives a f) : X.hom a = f := by rw [hom]; exact X.exists_hom.choose_spec a f h

variable {X} in
theorem Small.gives (h : X.Small a) : X.Gives a (X.hom a) := let ⟨_, h, _⟩ := h.exists_gives; h.hom_eq ▸ h

theorem hom_add_huge (b c) : X.hom (b + huge F V * c) = X.hom b := by rw [map_add, map_mul, Gives.huge.hom_eq, zero_mul, add_zero]

theorem hom_congr (h : ∀ᶠ j in (base F).𝒱, a j = b j) : X.hom a = X.hom b := by
  obtain ⟨d, c, s, e, z⟩ := X.exists_small (a - b)
  rw [← sub_eq_zero, ← map_sub, e, hom_add_huge, ← X.hom.map_zero]
  exact s.gives.unique (Small.gives fun _ => by simp) (h.mono fun j h => z j (sub_eq_zero.2 h))

theorem integral (a) : opImage (X.hom a) (ball 0) ≤ ball 0 := by
  obtain ⟨b, c, s, rfl, -⟩ := X.exists_small a
  obtain ⟨f, h, l⟩ := s.exists_gives
  rwa [hom_add_huge, h.hom_eq]

theorem scalar {k w} (h : (base F).Ratio k w) : opImage (X.hom (powers F V k)) (ball 0) = ball w := by
  have z : 0 ≤ w := ge_of_tendsto' h fun _ => by positivity
  have e {t} (z : 0 ≤ t) : opImage (X.hom (powers F V ((base F).nat t))) (ball 0) = ball t := let ⟨_, h, e⟩ := Gives.exists_scalar (X := X) z; h.hom_eq ▸ e
  have le {k m s t} (h : (base F).Ratio k s) (h' : (base F).Ratio m t) (l : s < t) :
      opImage (X.hom (powers F V m)) (ball 0) ≤ opImage (X.hom (powers F V k)) (ball 0) := by
    rw [X.hom_congr (b := powers F V k * powers F V (m - k)), map_mul, opImage_mul]
    · exact opImage_mono (X.integral _)
    exact (Base.eventually_lt h h' l).mono fun j l => powers_eq (Nat.cast_le.1 l.le)
  exact eq_ball_of_between (X.integral _) z (fun t l => have z := z.trans l.le; e z ▸ le h (Base.ratio_nat _ z) l) fun t z l => e z ▸ le (Base.ratio_nat _ z) h l

variable {X} in
theorem Small.idem (s : X.Small a) (h : a * a = a) (i) : IsIdempotentElem ((X.frame i).act fun n => X.mat i n a) :=
  (Acts.act_mul _ (s i) (s i)).symm.trans (by simp only [← map_mul, h])

theorem rank (h : a * a = a) : Tendsto (fun j => (finrank (LocalRingAtPrime (F.p j.1)) (a j).range / finrank (LocalRingAtPrime (F.p j.1)) (V j) : ℝ)) (base F).𝒱 (𝓝 ‖X.hom a‖) := by
  have (j : _) := Module.Free.of_basis (X.basis j); have (j : _) := Module.Finite.of_basis (X.basis j)
  have le {a b : ∀ j : F.I × τ, End (LocalRingAtPrime (F.p j.1)) (V j)} (h : b * b = b) (e : ∀ j, finrank (LocalRingAtPrime (F.p j.1)) (b j).range = finrank (LocalRingAtPrime (F.p j.1)) (a j).range) :
      ‖X.hom a‖ ≤ ‖X.hom b‖ := by
    let g j := (a j).range.subtype ∘ₗ (LinearEquiv.ofFinrankEq _ _ (e j)).toLinearMap ∘ₗ (b j).rangeRestrict
    choose c k using fun j => exists_factor (a := a j) (b := g j) (by simp [g, LinearMap.range_comp])
    have : a = g * b * c := funext fun j => LinearMap.ext fun v => (k j v).symm.trans <| by
      simp only [g, Pi.mul_apply, End.mul_apply, LinearMap.comp_apply]; congr 2; exact Subtype.ext (LinearMap.congr_fun (congrFun h j) _).symm
    grw [this, map_mul, map_mul, Op.rank_le_left, Op.rank_le_right]
  let d j := Matrix.toLinAlgEquiv (X.basis j) (.diagonal fun u => if u.1 < finrank (LocalRingAtPrime (F.p j.1)) (a j).range then 1 else 0)
  have m (j) : X.coords d j = .diagonal _ := LinearMap.toMatrix_toLin ..
  have k : d * d = d := funext fun j => by simp +contextual [d, ← map_mul]
  have s : X.Small d := fun i => .of_zero_one fun n u v => by rw [mat_apply, m, Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  have q (j) : finrank (LocalRingAtPrime (F.p j.1)) (V j) = X.Q j.1 j.2 := by simp [Module.finrank_eq_card_basis (X.basis j)]
  have l (j) := q j ▸ (a j).range.finrank_le
  have e (j) : finrank (LocalRingAtPrime (F.p j.1)) (d j).range = finrank (LocalRingAtPrime (F.p j.1)) (a j).range := Nat.cast_injective (R := LocalRingAtPrime (F.p j.1)) <| by
    rw [← trace_idem (congrFun k j), LinearMap.trace_eq_matrix_trace _ (X.basis j), ← coords, m]; simp [Fin.card_filter_val_lt, l]
  rw [(le k e).antisymm (le h fun j => (e j).symm), ← Op.rk_range, s.gives.2.range_eq (s.idem k)]
  have := s.gives.2.1
  refine tendsto_base (fun i => ?_) (F.limit.tendsto_rk fun i => Lin.Map.image _ ⊤)
  have := Acts.Faithful.ratio_rank (𝒜 := (X.frame i).toActs) (.block _) (.block _) (s i)
  rw [Acts.op_block] at this
  exact this.congr fun n => by
    rw [q]; classical simp [mat_apply, m, Matrix.rank_diagonal, apply_ite, Fintype.card_subtype, Fin.card_filter_val_lt, l (i, n)]

@[simps] def rep : Rep F.K (base F) V S where
  hom := X.hom
  congr := X.hom_congr
  on a := by
    obtain ⟨b, c, s, rfl, -⟩ := X.exists_small a
    have := s.gives.2.1
    rw [hom_add_huge, s.gives.2.eq]; exact F.limit.on_lim (.of_forall fun i => On.mono ((X.frame i).on_act (s i)) (X.sites i).le)
  integral := X.integral
  scalar := X.scalar
  rank := X.rank

theorem exists_prod (Y : Model F V' S') (d : Disjoint S S') : ∃ Z : Model F (fun j => V j ⊗[LocalRingAtPrime (F.p j.1)] V' j) (S ∪ S'), Z.rep.IsProd X.rep Y.rep := by
  choose G s e using fun i => (X.frame i).exists_kronecker (Y.frame i) (by rwa [X.sites, Y.sites])
  let Z : Model F (fun j => V j ⊗[LocalRingAtPrime (F.p j.1)] V' j) (S ∪ S') :=
    ⟨_, G, by simp [s, X.sites, Y.sites], fun j => ((X.basis j).tensorProduct (Y.basis j)).reindex (Width.split ..).symm⟩
  refine ⟨Z, fun a b => ?_⟩
  obtain ⟨a, c, h, rfl, -⟩ := X.exists_small a
  obtain ⟨b', c', k, q, -⟩ := Y.exists_small b
  have m (j) : Z.coords (fun j => map (a j) (b' j)) j = ((X.coords a j).kronecker (Y.coords b' j)).submatrix (Width.split _ _ _) (Width.split _ _ _) := by
    ext u v; obtain ⟨⟨u, u'⟩, rfl⟩ := ((X.Q j.1).split (Y.Q j.1) j.2).symm.surjective u
    simp [coords, Z, LinearMap.toMatrix_apply, Basis.tensorProduct_apply', mul_comm]
  have m (i n) : Z.mat i n (fun j => map (a j) (b' j)) =
      ((X.mat i n a).kroneckerMap (· * ·) (Y.mat i n b')).submatrix ((X.Q i).split (Y.Q i) n) ((X.Q i).split (Y.Q i) n) := by ext; simp [mat_apply, m]
  have : Z.Gives (fun j => map (a j) (b' j)) (X.hom a * Y.hom b') :=
    ⟨fun i => by simp only [m]; exact ((h i).kronecker (k i) fun _ _ => Adm.mul).submatrix ..,
      by convert h.gives.2.mul k.gives.2 with i; simp only [m]; exact e i _ _ (h i) (k i)⟩
  simp only [rep_hom, q, hom_add_huge]
  rw [← this.hom_eq, ← Z.hom_add_huge (fun j => map (a j) (b' j)) fun j => map (a j) (c' j) + map (c j) (b j)]
  congr 1; ext1 j; simp [q, map_add_left, map_add_right, map_smul_left, map_smul_right]; abel

theorem hasSquare : X.rep.HasSquare := fun g d => by
  let Y : Model F V (g '' S) := ⟨X.Q, fun i => (X.frame i).move g, by simp [X.sites], X.basis⟩
  obtain ⟨Z, h⟩ := X.exists_prod Y d
  refine ⟨Z.rep, fun a b => (h a b).trans (congrArg _ (show Y.hom b = (X.hom b).map _ from ?_))⟩
  obtain ⟨b, c, s, rfl, -⟩ := X.exists_small b
  have := s.gives.2.1
  rw [hom_add_huge, hom_add_huge, ← Op.graph_inj, Op.graph_map, s.gives.2.eq, (Small.gives (X := Y) s).2.eq, ← F.limit.lim_perm]
  congr 1; ext1; exact (Hom.map_graph ..).symm

end Model
end RankTwoForms.Points.Grid.Action
