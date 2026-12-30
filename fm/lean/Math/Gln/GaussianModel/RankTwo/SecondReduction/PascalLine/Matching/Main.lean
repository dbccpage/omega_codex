import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.Line.Main
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.Liouville
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.Rescaling
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.TermRank
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Main

noncomputable section
namespace RankTwoForms.Integers.Pascal.Matching
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Moduli Maass Planes Filter Topology Real

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] (T : Tangents Q) {ε : ℝ}

theorem tangent_self (e : 0 < ε) : ∀ᶠ n in atTop, ∀ t, ((T.V n).map (Θ.trNorm t ·)).Close ε ((T.V n).map (Θ.trNorm t ·)) := by
  obtain ⟨δ, d, H⟩ := close_embed Θ.field e
  filter_upwards [tendsto_atTop_diagonal.eventually (T.close 0 δ d)] with n c t
  exact H _ (T.field n) (T.field n) (by simpa [(T.field n).map_congr fun _ => Θ.trNorm_zero] using c)

variable [HasCopies L] [Q.OneOrbit] (same : ∀ p, Θ.primes.div p = W.primes.div p)
include same

theorem close_levels (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ (Λ : Levels W) (ω : ℝ), ∀ᶠ η in 𝓝 0, ∀ a ∈ logs,
    (line Unit (Λ.frame (exp a)) (1 / (n + 1))).Close ε ((T.V n).map (Θ.trNorm (ω + a + η) ·)) := by
  have P := isLine _ same
  obtain ⟨δ, d, s, H⟩ := Tripod.ByRanks.out ε e
  obtain ⟨γ, pos, close⟩ := P.close δ d
  filter_upwards [exists_shift T P d, tangent_self T d, eventually_unit pos one_pos] with n shift self unit
  obtain ⟨S, c, on⟩ := T.sites n
  obtain ⟨Λ, disj⟩ := Levels.exists_fresh W c
  replace on := on.on disj.subset_compl_right
  have nat := Natural.eval (T.old n) on (1 / (n + 1))
  have o : 0 < δ * (1 / (n + 1)) / 22 := by positivity
  obtain ⟨ν, _, U, loss⟩ := Natural.exists_loss nat s
  obtain ⟨p, h⟩ := U.exists_place same Q o
  obtain ⟨v, ⟨u, good⟩, shift, above⟩ := (h.and_eventually ((shift Λ p).and (placeLaw Θ.primes p).ae_ord_pos)).exists
  obtain ⟨Ω, _, _, ⟨j⟩⟩ := Tripod.exists_complete (Fib v)
  obtain ⟨ω, shift⟩ := shift u above j
  obtain ⟨a, m, k, good⟩ := good ω
  refine ⟨Λ, ω + k * log p, (s.eventually_all.2 fun σ _ => (nat σ).eventually_rk same o).mono fun η level a' m' => ?_⟩
  have on (t) : ((T.V n).map (Θ.trNorm t ·)).In (On Λ.sitesᶜ) := have m := T.field n
    ⟨Θ.on_tr (t, 0) m.1 on.1, fun s => ⟨Θ.on_tr (t, 0) (m.2 s).1 (on.2 s).1, Θ.on_tr (t, 0) (m.2 s).2.1 (on.2 s).2.1, Θ.on_tr (t, 0) (m.2 s).2.2 (on.2 s).2.2⟩⟩
  have on' (l c) : (line Unit (Λ.frame l) c).In (On Λ.sites) := ⟨Class.bot _, fun _ => ⟨Λ.on_kernel, Λ.on_kernel, Λ.on_kernel⟩⟩
  have scale := (exp_pos a').trans_eq (Λ.scale_width (exp_pos a')).symm
  rw [div_one] at unit
  refine H ⟨_, (on' ..).map fun _ h => j.on (on_val v h), (on _).map (f := fun X => j (val v X)) fun _ h => j.on (on_val v h)⟩ ⟨_, on' .., on _⟩ (shift a k)
    (close (Λ.frame _) (Λ.frame _) _ _ scale scale unit unit (by simpa using pos.le)).left (self _).left fun σ i => ?_
  have h := (abs_sub_le ..).trans (add_le_add ((loss σ i _ (val v) _ _).trans good) (level σ i _ a m a' m'))
  have rank {K : Lin} [Ranked K] (φ : Lax L K) (a t) : ((line Unit (Λ.frame (exp a)) (1 / (n + 1))).map (φ ·)).rank ((T.V n).map fun X => φ (Θ.trNorm t X)) σ =
      rk (((line Unit (Λ.frame (exp a)) (1 / (n + 1))).map (φ ·)).eval ((T.V n).map fun X => φ (Θ.trNorm t X)) σ) / (1 / (n + 1)) := by
    simp [Rough.rank, Rough.null, Rough.map, line, (T.starts n).zero, (T.starts n).unit]
  erw [← Rough.map_map (val v ·) (j ·), ← Rough.map_map (fun X => val v (Θ.trNorm _ X)) (j ·), Rough.rank_map _ _ _ j.toEmb, rank (val v).toLax, rank (Hom.id L).toLax]
  rw [← sub_div, abs_div, abs_of_pos unit.1, div_le_iff₀ unit.1]; exact h.trans_eq (by ring)

theorem close_frames (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ ω, ∀ (M : Width τ) [M.Linear] (F : Frame W M), 0 < M.scale →
    (line (Fin (n + 1)) F 1).Close ε ((T.V n).map (Θ.trNorm (ω + log M.scale) ·)) := by
  obtain ⟨δ, d, H⟩ := Moduli.Transitive.out ε e
  obtain ⟨γ, pos, close⟩ := (isLine _ same).close δ d
  filter_upwards [close_levels T same d, tangent_self T d, eventually_unit pos one_pos] with n ⟨Λ, ω, h⟩ self unit
  refine ⟨ω + log (n + 1), fun M _ F o => ?_⟩
  obtain ⟨r, p, h⟩ := Metric.eventually_nhds_iff.1 (h.and (eventually_abs_sub_lt 0 pos))
  obtain ⟨a, m, l, l'⟩ := exists_mem_logs (lt_add_of_pos_right (log (n + 1) + log M.scale) p)
  obtain ⟨h, near⟩ := @h (log (n + 1) + log M.scale - a) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have scale := (exp_pos a).trans_eq (Λ.scale_width (exp_pos a)).symm
  rw [div_one] at unit
  have one : 1 ∈ Set.Ioc 0 (γ * Nat.card (Fin (n + 1))) := ⟨one_pos, by simpa using (div_le_iff₀ n.cast_add_one_pos).1 unit.2⟩
  refine H _ _ _ _ _ (line Unit (Λ.frame (exp a)) (1 / (n + 1))) _ (fun ι _ _ => (World.exists_packing ι).imp fun _ h => ⟨h.1, trivial⟩)
    (close _ _ _ _ o o one one (by simpa using pos.le)) (close _ _ _ _ scale scale unit unit (by simpa using pos.le)) (self _)
    (close _ _ _ _ o scale one unit (near.le.trans_eq' (congrArg _ ?_))) (by simpa [add_assoc] using h a m)
  rw [Λ.scale_width (exp_pos a), log_mul unit.1.ne' (exp_ne_zero a)]; simp; ring

theorem models [HasUnits L] [DecidableEq Fld] (T : Tangents Q) : Q.Models W {none, some 0, some 1} := fun ε e => by
  have P := isLine _ same
  obtain ⟨δ, d, H⟩ := HasUnits.out (L := L) ε e
  obtain ⟨n, ⟨ω, close⟩, near, unit⟩ := ((close_frames T same d).and ((T.near δ d).and (eventually_unit d one_pos))).exists
  obtain ⟨S, c, on⟩ := T.sites n
  have m := T.field n
  let A (b : Option Fld) (t) := (b.elim ((T.V n).A t) fun b => if b = 0 then (T.V n).x t else (T.V n).m t).comap (coord 0)
  have mem {P : Class L} (h : (T.V n).In P) (b t) : P (A b t) := P.comap (by have := h.2 t; cases b <;> simp only [Option.elim] <;> grind)
  refine ⟨fun b t => Θ.trNorm ω (A b t), S, c, fun b t => ⟨Θ.tr_mem _ (mem m _ _), Θ.on_tr _ (mem m _ _) (mem on _ _)⟩, fun M _ F R o inf disj p v u above ξ leg => ?_⟩
  obtain ⟨i, starts, steps⟩ := P.starts F (Fin (n + 1))
  have k {X : L.Sub (Fin (T.size n + 1))} (m : Θ.field X) (o : On S X) : On (S ∪ F.sites) (Θ.trNorm (ω + log M.scale) X) := On.mono (Θ.on_tr _ m o) (by simp)
  have f {v c ε} : On (S ∪ F.sites) (F.kernel (Fin (n + 1)) v c ε) := On.mono F.on_kernel (by simp)
  have pos : 0 < 1 * log p / classDeg := by have := log_prime_pos p; have := classDeg_pos; positivity
  rw [power_eq, ← same, ord_place_smul v (Θ.primes.div_nonneg p) pos.le, mul_pos_iff_of_pos_left pos] at above
  obtain ⟨U, a, b, h⟩ := H (V' := (T.V n).map (Θ.trNorm (ω + log M.scale) ·)) (j := 0) starts
    ⟨by simp [Rough.map, (T.starts n).zero], (T.starts n).unit, by simp [Rough.map, (T.starts n).one, Class.top]⟩ (c.union F.finite.countable) inf (by simp at disj ⊢; tauto)
    ⟨Class.bot _, fun _ => ⟨f, f, f⟩⟩ ⟨k m.1 on.1, fun s => ⟨k (m.2 s).1 (on.2 s).1, k (m.2 s).2.1 (on.2 s).2.1, k (m.2 s).2.2 (on.2 s).2.2⟩⟩ (close M F o)
    (P.near F _ above δ d 1 ⟨one_pos, by simpa using (div_le_iff₀ n.cast_add_one_pos).1 ((div_one _).ge.trans unit.2)⟩) (near _ _ u)
  refine ⟨U, a, b, fun b s t l => ?_⟩
  replace h := h t l
  simp only [List.forall_mem_cons, steps t l, Rough.map] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at s; rw [Θ.tr_tr _ _ (mem m _ _), Q.O.tr_eq_trNorm _ (mem (T.old n) _ _), Prod.fst_add, leg]
  obtain rfl | rfl | rfl := s <;> simp [A, m.2 t, h, -step]

end RankTwoForms.Integers.Pascal.Matching
