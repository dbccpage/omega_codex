import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.LiftOfRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Lifts.BracketTestApproximation

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Generic

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Transport.Frame (rowModuleFunctor)
open scoped NNReal ENNReal

theorem len_subquotient_le {r} {l : Stage r} (M : l.Mod) (X Y : Part ((rowModuleFunctor _ _).obj M)) (a) : len ((Y.sp X (hasRows_rowModule _)).obj a) ≤ len (M.obj a) :=
  (Part.len_subquotient_eq ..).trans_le (ENNReal.toReal_le_of_le_ofReal (len_nonneg _) ((QuaternionForms.Gauge.mono _ le_top bot_le).trans ((elen_eq_top_bot _).ge.trans (Frame.length_gradedPoints_obj ..).le)))

set_option maxHeartbeats 1600000 in
theorem exists_tame (r K : ℕ) [NeZero r] : ∀ᶠ N : ℕ in atTop, ∀ {𝒰} {L : ℕ → Stage r} (M : Weak N 𝒰 L), ∃ (ρ : M.FiniteModuleReading K) (β : ∀ i, Prime.Lift.Bounds (L i).G),
    Prime.Rays.Gives ρ (fun i => (β i).Hold (L i).κ (L i).h) ∧ Prime.Rays.Gives ρ fun i _ => (withUnit (L i) (M.y i)).κ.Has (L i).h := by
  obtain ⟨T, le, flat⟩ := exists_flat r K
  filter_upwards [flat, exists_embedding r T, eventually_gt_atTop T] with N flat embed big 𝒰 L M
  obtain ⟨E, deep, loses⟩ := embed M
  obtain ⟨m, bound⟩ := ((eventually_all_finset (Icc 1 K)).2 fun n _ => (eventually_ge_atTop _).mono fun m l i => ((M.bounded n).choose_spec i).trans (c := m) l).exists
  have mem {n} (m : n ∈ Icc 1 K) : 1 ≤ n ∧ n ≤ T := mem_Icc.1 (Icc_subset_Icc_right le m)
  obtain ⟨mod, e⟩ : ∃ m : ∀ i, Part (M.V i) → Part (M.V i) → (L i).Mod, ∀ i, m i = (E i).mod := ⟨_, fun _ => rfl⟩
  have lens {δ} (pos : 0 < δ) : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 K, ∀ ⦃X Y⦄, M.Steady X → M.Steady Y →
      letI a := len ((mod i (Y i) (X i)).obj (n • (L i).h)); a ≤ gap (Y i) (X i) (n • (M.𝔹 i).h) ∧ gap (Y i) (X i) (n • (M.𝔹 i).h) ≤ a + δ :=
    (loses δ pos).mono fun i k n o X Y x y => by
      have := (k.len_mod (mem o) (.inr rfl) (Y i) (X i)).2.2
      rw [(E i).gap_eq (x i) (y i)] at this; rw [e]; exact this
  have fit {X Y : M.Parts} (x : M.Steady X) (y : M.Steady Y) : IsFit 𝒰 K fun i => mod i (Y i) (X i) := ⟨m, (lens one_pos).mono fun i k n o =>
    ⟨(k n o x y).1.trans (le_trans (ENNReal.toReal_mono ((M.weak i).finite (nsmul_mem (M.nef i) n))
      ((QuaternionForms.Gauge.mono _ le_top bot_le).trans (elen_eq_top_bot _).ge)) (bound n o i)), by simp only [e]; exact fun s u => ((E i).inverts (x i) (y i) (mem o)).1 s (.inr u)⟩⟩
  have key {X Y η} (x : M.Steady X) (y : M.Steady Y) (pos : 0 < η) (reg : M.KoszulHomologyLE Y X η) : ∃ Q : ∀ i, (L i).Cx, IsDeep 𝒰 Q ∧ ∀ᶠ i in 𝒰,
      (Casts ((Y i).mod (X i)) ((rowModuleFunctor _ _).obj (mod i (Y i) (X i))) (L i).κ (L i).h K (N * η) ∧ IsNear (L i).κ (L i).h K (mod i (Y i) (X i)) (Q i) (N * η)) ∧
        (L i).κ.Under (L i).h (N * (L i).κ.gauge (L i).h · (E i).F) (Q i) ∧ (withUnit (L i) (M.y i)).κ.Has (L i).h (Q i) := by
    choose Q spec using fun i => show ∃ Q : (L i).Cx, (E i).Loses η ∧ (∀ n ∈ Icc 1 T, koszul (M.𝔹 i) ((Y i).mod (X i)) (n • (M.𝔹 i).h) ≤ .ofReal η) →
        (Casts ((Y i).mod (X i)) ((rowModuleFunctor _ _).obj (mod i (Y i) (X i))) (L i).κ (L i).h K (N * η) ∧ IsNear (L i).κ (L i).h K (mod i (Y i) (X i)) Q (N * η)) ∧
          (∀ θ ∈ Set.Icc 0 1, (L i).κ.gauge (L i).h θ Q ≤ N * (L i).κ.gauge (L i).h θ (E i).F) ∧ (withUnit (L i) (M.y i)).κ.Has (L i).h Q by
      have pick {p : Prop} {q : (L i).Cx → Prop} (h : p → ∃ Q, q Q) : ∃ Q, p → q Q := (em p).elim (fun k => (h k).imp fun _ x _ => x) fun no => ⟨(E i).F, (no ·|>.elim)⟩
      refine pick fun k => ?_
      obtain ⟨cast, Q, near, gauge⟩ := flat (η := η) (E i) (M.small i) (x i) (y i) k.1 k.2
      rw [← e] at cast near; exact ⟨Q, ⟨cast.forget, near.forget⟩, gauge, near.1⟩
    replace reg := ((loses η pos).and (reg.mono fun _ k n (m : n ∈ Icc 1 T) => k n (Icc_subset_Icc_right big.le m))).mono spec
    exact ⟨Q, (deep.modulus.smul (x := N) (mod_cast by omega)).deep (L := L) (reg.mono fun _ k => ⟨k.1.2.has, k.2.1⟩), reg⟩
  refine ⟨⟨fun Y X i => mod i (Y i) (X i), fun {σ X Y Z} rank x y z u v => rank_ext rank (fun i => ?_) (fit x z) (fit y z), fun {σ} X rank => Generic.rank_zero rank fun i => ?_,
    fun {σ X Y X' Y' η} rank x y x' y' u v k => ?_, fun x y pos reg => (key x y pos reg).imp fun _ => .imp_right (·.mono fun _ => And.left)⟩,
    fun i => ⟨(N * (L i).κ.gauge (L i).h · (E i).F), by simpa using! (Prime.Lift.tendsto_gauge (E i).has).const_mul (N : ℝ), fun a => len ((Language.Thick.coh 0 (E i).F).obj a)⟩,
    fun X Y _ x y pos reg => (key x y pos reg).imp fun _ => .imp_right (·.mono fun i k => ⟨k.1, k.2.1, fun a => ?_⟩),
    fun X Y _ x y pos reg => (key x y pos reg).imp fun _ => .imp_right (·.mono fun i k => ⟨k.1, k.2.2⟩)⟩
  · rw [e]; exact (E i).exists_short (u i) (v i)
  · rw [e]; exact (E i).len_self _
  · choose f eq using fun i => show ∃ f : mod i (Y i) (X i) ⟶ mod i (Y' i) (X' i), ∀ a, RamanujanBound.rank (f.app a) = len ((mod i (Y i) (X' i)).obj a) by
      rw [e]; exact (E i).exists_map (u i) (v i)
    refine le_of_forall_pos_le_add fun ε p => ?_
    obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt p (2 * K ^ 2 : ℝ)
    refine (rank.near (η := K * (η + 2 * δ)) f (fit x y) (fit x' y') ?_).trans (by linarith)
    filter_upwards [k, lens pos] with i k l
    refine (sum_le_card_nsmul _ _ (η + 2 * δ) fun n o => ?_).trans_eq (by simp [mul_add])
    rw [isoError_eq, eq]; linarith only [k n o, (l n o x y).1, (l n o x' y').1, (l n o x' y).2]
  dsimp only; rw [e]; exact len_subquotient_le ..

end FormsAsCovers.Summit.Generic
