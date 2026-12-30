import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.RayExistence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix
open Weak (ample isConvex_of_ample)
open Products.Lat (Divides)
open Robustness.Link.Wide (OnBase)
open Diagonal.PartialClassEmbedding (ground_mem)
local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {o Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (X.E n)}
local notation "𝐡" => Tests.Space.polar H

variable (Y) in
def rooted : Subring.center X.self.Ring →+* Subring.center Y.Ring := (Diagonal.PartialClassEmbedding.ground Y).restrict _ _ fun s c => Subring.mem_center_iff.2 fun t =>
  Language.Thick.commute_tower (S := .univ) Y.tower (Nominal.lies t) (.of_fixed fun g => funext fun n =>
    (_root_.map_smul (UltraPower.map late Y.change.hom) g (s n)).symm.trans (congrArg _ (congrFun (Inner.central_fixed g ⟨s, c⟩) n)))

variable (Y) in
theorem exists_rooted {v} (c : Cvx v) : ∃ z : Fin (d + 1) → _, Divides Y z v (d • v) ∧ ∀ j, ∃ w : Subring.center X.self.Ring, w.1 ∈ X.self.all.sec v ∧ rooted Y w = z j := by
  obtain ⟨z, h, m⟩ := Diagonal.PartialClassEmbedding.exists_ground Y c
  refine ⟨z, ⟨(m · |>.1), fun D k s m => ?_⟩, fun j => ?_⟩
  · obtain ⟨b, m, e⟩ := Model.exists_sum_of_koszul (N := fun j => Y.all.sec (D + j • v)) (s := s) (by rwa [succ_nsmul, ← add_assoc]) fun _ => Model.Over.koszul_of_isChart h k
    exact ⟨b, m, e ▸ Finset.sum_congr rfl fun j _ => (Subring.mem_center_iff.1 (z j).2 _).symm⟩
  obtain ⟨w, sec, e⟩ := (m j).2
  have inj : Function.Injective (Diagonal.PartialClassEmbedding.ground Y) := (UltraPower.map late Y.change.hom).injective.comp_left
  exact ⟨⟨w, Subring.mem_center_iff.2 fun t => inj (by rw [RingHom.map_mul, RingHom.map_mul, e, Subring.mem_center_iff.1 (z j).2])⟩, sec, Subtype.ext e⟩

set_option maxHeartbeats 800000 in
theorem Inner.IsLean.exists_rooted {R : Inner Y H A} (k : R.IsLean 𝓑) (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (on : OnBase 𝓑 Z) (cZ : Cvx Z.1) :
    ∃ w : Subring.center X.self.Ring, w.1 ∈ X.self.all.sec Z ∧ ∀ m {a : Deg H}, Cvx a.1 → (R.bare h c m).dim a ≤ Mx.rk ((R.bare h c m).act a (a + Z) (rooted Y w)) := by
  obtain ⟨⟨z, div, low⟩, Λ, _, χ₀, t, const₀, many⟩ := And.intro (Prime.exists_rooted Y cZ) (exists_many X.self)
  choose z₀ sec₀ eq₀ using low
  let χ := (Diagonal.PartialClassEmbedding.ground Y).comp χ₀
  have const (x) : χ x ∈ Y.all.sec 0 ∧ ∀ s, Commute (χ x) s :=
    ⟨ground_mem Y (const₀ x).1, fun s => (Subring.mem_center_iff.1 (rooted Y ⟨χ₀ x, Subring.mem_center_iff.2 fun s => ((const₀ x).2 s).symm⟩).2 s).symm⟩
  have am (n : ℕ) : ample H ((1 / (n + 1) : ℝ) • 𝐡) := ⟨1 / (n + 1), by positivity, by rw [Over.lower, sub_self]; exact .zero⟩
  have all (i : I) := (Robustness.Link.Wide.Cone.eventually_injective (C := R.bare h c i.1) (isConvex_of_ample (am i.2.1)) cZ (ε := 1 / (i.2.2 + 1)) (by positivity) χ const many div.mem
    (fun _ j => Subring.mem_center_iff.1 (z j).2 _) fun b late => k.separates h c _ on cZ div (Robustness.Link.Wide.Cone.isConvex_of_isConvex_sub (isConvex_of_ample (am _)) late))
  obtain ⟨x, good⟩ := (Set.ne_univ_iff_exists_notMem _).1 fun e => Cardinal.not_countable_real (e ▸ Set.countable_iUnion fun i => (mem_cofinite.1 (all i)).countable)
  simp only [Set.mem_iUnion, not_exists, Set.mem_compl_iff, not_not] at good
  obtain ⟨w, sec, e⟩ : ∃ w : Subring.center X.self.Ring, w.1 ∈ X.self.all.sec Z ∧ (rooted Y w).1 = ∑ j, χ (t x ^ j.1) * z j :=
    ⟨⟨∑ j, χ₀ (t x ^ j.1) * z₀ j, sum_mem fun j _ => Subring.mul_mem _ (Subring.mem_center_iff.2 fun s => ((const₀ _).2 s).symm) (z₀ j).2⟩,
      show ∑ j, χ₀ (t x ^ j.1) * (z₀ j).1 ∈ _ from sum_mem fun j _ => by simpa only [zero_add] using X.self.all.mul (const₀ _).1 (sec₀ j),
      by change Diagonal.PartialClassEmbedding.ground Y (∑ j, χ₀ (t x ^ j.1) * z₀ j) = _; simp only [map_sum, RingHom.map_mul, ← eq₀]; rfl⟩
  have mem : (rooted Y w).1 ∈ Y.all.sec Z := ground_mem Y sec
  replace good (m) (n : ℕ) : letI a := (1 / (n + 1) : ℝ) • 𝐡; (R.bare h c m).dim a ≤ Mx.rk ((R.bare h c m).act a (a + Z) (rooted Y w)) := by
    rw [e]; exact le_of_forall_pos_le_add fun ε p => (exists_nat_one_div_lt p).elim fun j l => le_trans (good (m, n, j)) (add_le_add le_rfl l.le)
  refine ⟨w, sec, fun m a p => le_of_forall_pos_le_add fun ε pos => ?_⟩
  obtain ⟨n, -, near⟩ := ((tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Nat.one_div_pos_of_nat⟩).eventually ((k.isFlat h c m).thick p pos)).exists
  have l := k.dim_le_rank_act_add₂ h c m on cZ mem (am n) p (good m n)
  have big := k.big.smul (Nat.one_div_pos_of_nat (n := n))
  rw [add_comm _ a] at l
  generalize (1 / (n + 1) : ℝ) = θ at l near big
  have q : Cvx (a + θ • 𝐡).1 := p.add big.convex
  have one := mem_step (u := θ • 𝐡) (Y.all.one big.nonneg) a
  have u := ((R.bare h c m).rk_mul (c := a + θ • 𝐡 + Z) p q one (q.add cZ) (mem_step mem _)).2.2
  have v := ((R.bare h c m).rk_mul (b := a + Z) (c := a + θ • 𝐡 + Z) p (p.add cZ) (mem_step mem a) (q.add cZ) (mem_shift one Z)).1
  rw [mul_one] at u; rw [one_mul] at v
  linarith only [u, v, l, near]

theorem Yoneda.Sites.exists_root {F : Type} [OpField F] (c : B.Cell tripleUltrafilter) [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M}
    {N : Sites T A} {n : Deg H → ℕ} {R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (n a)} (k : (inner R).IsLean 𝓑) (on : OnBase 𝓑 Z) (cZ : Cvx Z.1) {Φ} (first : IsOpen Φ R) :
    ∃ y : Subring.center X.self.Ring, (IsUnit y ∧ y.1 ∈ X.self.all.sec ↑(Φ + Z)) ∧ ((inner R).allPoles N.splits).Mem (Φ + Z) (rooted Y y) := by
  obtain ⟨V⟩ : Nonempty c.Cover := inferInstance
  obtain ⟨y, sec, l⟩ := k.exists_rooted N.splits V.cell on cZ
  obtain ⟨w, more, zero, unit⟩ := exists_fill cZ y
  have mem : (rooted Y y).1 ∈ Y.all.sec Z := ground_mem Y sec
  have pole : ((inner R).allPoles N.splits).Mem Z (rooted Y y) := ⟨cZ, mem, fun {a} p => exists_local_of_box (b := a + Z) c R V ⟨p, p.add cZ, fun _ => mem_step mem a⟩
    ((k.size c 0 p).symm.trans ((k.dim_eq N.splits c 0 on cZ p).symm.trans (k.size c 0 (a := a + Z) (p.add cZ))))
    fun m => (k.exists_inverse N.splits V.cell m on cZ mem p (l m p)).imp fun _ => And.left⟩
  refine ⟨y + w, ⟨unit, X.self.sec_le (le_add_of_nonneg_left first.2) (add_mem sec more)⟩, ?_⟩
  simpa using ((inner R).allPoles N.splits).mul (first.mem c) ((inner R).pole_add (w := rooted Y w) pole (by rw [← RingHom.map_mul, zero, RingHom.map_zero]) (ground_mem Y more))

end FormsAsCovers.Summit.Prime
