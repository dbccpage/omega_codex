import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.FilteredModules
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.SingleDepthFormulas
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.ValuesAndJets

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations CategoryTheory Limits Lifting Degrees Filter Topology RankTwoForms Finset Nets
open RamanujanBound hiding len len_nonneg len_add
open ValuedField
open SteinbergRankThree (Bop)

theorem eventually_pi_near {X : Type*} {r : X → ℝ} {P : (X → ℝ) → Prop} (h : ∀ᶠ ρ in 𝓝 r, P ρ) :
    ∀ᶠ x : Finset X × ℝ in atTop ×ˢ 𝓝[>] 0, ∀ ρ : X → ℝ, (∀ m ∈ x.1, |ρ m - r m| ≤ x.2) → P ρ := by
  rw [nhds_pi] at h
  obtain ⟨I, t, m, l⟩ := mem_pi'.1 h
  exact ((eventually_ge_atTop I).prod_mk (nhdsWithin_le_nhds ((eventually_all_finset I).2 fun i _ => eventually_closedBall_subset (m i)))).mono
    fun x k ρ e => l fun i m => k.2 i m (e i (k.1 m))

theorem _root_.SteinbergForms.Lifting.Rep.image_blockMap_eq {L : Lin} {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {σ : J → Type} [∀ a, Finite (σ a)] (R : Rep L A σ)
    {X Y : ∀ a, L.Sub (σ a)} (l : X ≤ Y) (h : ∀ a, (R.act a a 1).image (Y a) ≤ X a) (m : A.Block) :
    (blockMap fun i j => R.act (m.src i) (m.tgt j) (m.entry i j)).image (.sigma fun _ => X _) =
      (blockMap fun i j => R.act (m.src i) (m.tgt j) (m.entry i j)).image (.sigma fun _ => Y _) := by
  ext y; simp only [mem_image_blockMap]
  refine ⟨fun ⟨x, a, b⟩ => ⟨x, fun i => l _ (a i), b⟩, fun ⟨x, a, b⟩ => ⟨_, fun i => h _ (Lin.Map.mem_image.2 ⟨_, a i, rfl⟩), fun j => (sum_congr rfl fun i _ => ?_).trans (b j)⟩⟩
  rw [← Lin.Map.comp_apply, ← R.act_mul (m.mem i j) (A.one_mem _), mul_one]

variable [SteinbergRankThree.Datum] {n r W : ℕ} {ι κ : Type} [Fintype κ] [DecidableEq κ] {A : Nets κ r} {S : ι → A.Parts}

theorem Divisor.Primitive.diff {D E : Divisor n} (h : D.Primitive) (k : E.Primitive) : (D - E).Primitive := fun l m => by
  classical exact (mem_union.1 (Finsupp.support_sub m)).elim (h l) (k l)

namespace Stokes.Ring
variable (𝒜 : Stokes.Ring n)

abbrev degrees : Degrees 𝒜.B {D : Divisor n // D.Primitive} :=
  ⟨fun D E => 𝒜.sec (E - D), fun _ => by simpa using 𝒜.one_mem, fun h k => by simpa using 𝒜.mul_mem h k⟩

variable {𝒜}

abbrev ofBlock (m : 𝒜.degrees.Block) : 𝒜.Matrix := ⟨m.β, m.α, (m.src ·), (m.tgt ·), .of fun j i => m.entry i j, fun i => (m.src i).2, fun j => (m.tgt j).2, fun j i => m.mem i j⟩

namespace Module
variable (Q : 𝒜.Module) {θ : ℝ}

abbrev rep : Rep Q.K 𝒜.degrees fun _ => Unit := ⟨fun _ _ s => Bop.val (Q.value s), fun _ _ => by simp, fun _ _ => by simp only [map_mul]; rfl⟩

abbrev chain (p : Fin 2) (h : ∀ k D, twist θ (Q.step p k D) ≤ Q.step p (k + 1) D) : (Q.rep.map sub).Chain θ :=
  ⟨(Q.step p · ·.1), fun k => ⟨fun m l => Q.act_le p k m (Lin.Map.mem_image.2 ⟨_, l, rfl⟩), by simp⟩, fun _ _ l _ => Q.antitone p l _, fun _ _ => h ..⟩

theorem ranks_chain {p} (h : ∀ k D, twist θ (Q.step p k D) ≤ Q.step p (k + 1) D) {k l} (le m) : ((Q.chain p h).pair k l le).mod.ranks m = Q.len (ofBlock m) p k l := by
  rw [Rep.Lattice.ranks_eq, ← len_reindex (Equiv.sigmaUnique m.β fun _ => Unit) _ _
    ((Rep.Lattice.image_le ((Q.chain p h).stable k) m).trans_within (.sigma fun _ => (Q.chain p h).step_within ..))]
  have e {α : Type} [Finite α] (X : α → Q.K.Mod Unit) : (Lin.Sub.sigma X).reindex (Equiv.sigmaUnique α fun _ => Unit) = .inter fun i => (X i).comap (.pull fun _ => i) := by
    ext; simp [Function.comp_def]
  rw [Module.len, ← e, ← e]; congr 1
  ext y
  simp only [Lin.Sub.mem_reindex, mem_act, onMap_blockMap]
  refine ((Equiv.sigmaUnique m.α fun _ => Unit).arrowCongr (.refl _)).exists_congr fun x => and_congr .rfl ?_
  simp [funext_iff, Sigma.forall, Unique.forall_iff, Bop.toMap, Function.comp_def]

end Module
end Stokes.Ring

namespace Annulus
open Filling.Stokes.Ring (ofBlock)
variable {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} (𝒜 : Annulus Y)

theorem acts (i) {D E s} (m : s ∈ 𝒜.degrees.hom D E) : (Y i).Acts D E (𝒜.res i s) := ⟨(𝒜.res_mem i (E.2.diff D.2) m).mem, 𝒜.off_res i s⟩

abbrev rep (i) : Rep (K i) 𝒜.degrees fun D => Fin ((Y i).dim D) where
  act D E s := (Y i).act D E (𝒜.res i s)
  act_add h k := ((Y i).gauss.act_congr (𝒜.acts i (add_mem h k)) ((𝒜.acts i h).add (𝒜.acts i k)) (𝒜.res_add ..)).trans ((𝒜.acts i h).act_add (𝒜.acts i k))
  act_mul h k := ((Y i).gauss.act_congr (𝒜.acts i (𝒜.degrees.mul_mem h k)) ((𝒜.acts i h).mul (𝒜.acts i k)) (𝒜.res_mul ..)).trans ((𝒜.acts i h).act_mul (𝒜.acts i k))

theorem act_res_one (i) (D : {D : Divisor n // D.Primitive}) : (Y i).act D D (𝒜.res i 1) = (Y i).act D D 1 :=
  (Y i).gauss.act_congr (𝒜.acts i (𝒜.degrees.one_mem D)) (.one le_rfl) (𝒜.res_one i)

theorem integral (i) {D E s} (m : s ∈ 𝒜.degrees.hom D E) : ((𝒜.rep i).act D E s).act (ball 0) ≤ ball 0 := (Y i).act_le (𝒜.res_mem i (E.2.diff D.2) m) (𝒜.off_res i s)

theorem stable (i) : (𝒜.rep i).Stable fun D => (Y i).frame D := Rep.stable_iff.2 ⟨fun _ _ _ m => (𝒜.acts i m).image_le _, fun D => Lin.Map.image_le_iff.2 fun x _ => by
  simpa [act_res_one, sub_eq_zero] using congr($((Frames.Acts.one (Y := (Y i).toFrames) (le_refl D.1)).one_comp) x)⟩

theorem lattice (i) : (𝒜.rep i).Lattice (fun D => (Y i).frame D) fun D => lat ((Y i).frame D) :=
  ⟨𝒜.stable i, ⟨fun m l => Lin.Sub.mem_inf.2 ((Lin.Sub.mem_inf.1 l).imp (((𝒜.stable i).map sub).mem m) fun l => 𝒜.integral i m (Lin.Map.mem_image.2 ⟨_, l, rfl⟩)),
    fun l => ((𝒜.stable i).map sub).one (lat_le_sub _ l)⟩, fun _ => lat_within_ball .., fun _ => span_lat _⟩

theorem map_ofBlock (m i) : 𝒜.map (ofBlock m) i = blockMap fun a b => (𝒜.rep i).act (m.src a) (m.tgt b) (m.entry a b) :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ext1; simp only [Lin.Map.comp_apply]; congr!)

theorem act_ofBlock (m i) : (𝒜.map (ofBlock m) i).act (ball 0) =
    (blockMap fun a b => ((𝒜.rep i).map sub).act (m.src a) (m.tgt b) (m.entry a b)).image (.sigma fun a => lat ((Y i).frame (m.src a))) := by
  rw [map_ofBlock, Lin.Map.act, onMap_blockMap, ← sigma_ball]
  exact (((𝒜.rep i).map sub).image_blockMap_eq (X := fun D => lat ((Y i).frame D)) (fun _ => lat_le_ball _)
    (fun D => le_inf ((𝒜.acts i (𝒜.degrees.one_mem D)).act_le_sub _) (𝒜.integral i (𝒜.degrees.one_mem D))) m).symm

theorem ranks_cut {θ} (p : 0 ≤ θ) (i m) : ((𝒜.lattice i).cut θ).mod.ranks m = (Y i).unit * 𝒜.len (ofBlock m) i θ := by
  rw [len, mul_div_cancel₀ _ (Y i).unit_pos.ne', Rep.Lattice.ranks_cut _ p, act_ofBlock, depthRanks, Lin.Map.act, onMap_blockMap]
  refine congrArg (ValuedField.len · _) (congrArg _ ?_)
  rw [lat, hom_sigma, ← sigma_ball]; ext; simp [lat, forall_and, -sigma_ball]

variable {𝒜} {α : Type} [Fintype α] {𝔣 : Shape 𝒜.degrees A α}

theorem small {δ i j} (p : 0 < δ) (e : 𝔣.φ (S j).ϖ = 𝒜.pw δ) (a M) : ((𝔣.rep (𝒜.rep i)).act a a (S j).ϖ).act M ≤ twist δ (((𝔣.rep (𝒜.rep i)).act a a 1).act M) := by
  have o : (Bop.power (K i) δ).1.On (Y i).sitesᶜ := Off.pw (P := Unit) ()
  simp only [e, map_one, act_res_one]
  rw [(Y i).gauss.act_congr (𝒜.acts i (by simpa using 𝒜.power_mem_aux p.le)) (.const o) (𝒜.res_power i δ), (Y i).act_const _ o, act_comp]
  erw [FilledFibreForms.diag_scalarMap, act_scalarMap]

abbrev row (f : 𝔣.Row) (a : κ → ℕ) : 𝒜.degrees.Block := ⟨fun k => 𝔣.deg (some k) a, fun _ : Unit => 𝔣.deg none a, fun k _ => f.form k, fun k _ => f.mem k a⟩

omit [Fintype κ] in
theorem image_row (Q : 𝒜.Module) (f : 𝔣.Row) (a M) : (ofBlock (row f a)).image Q.value M = f.image (Q.rep.map sub) (M ·) a ∧ (ofBlock (row f a)).goal M = M (𝔣.deg none a) := by
  refine ⟨SetLike.ext fun y => Lin.Map.mem_image.trans (.trans (((Equiv.refl α).arrowCongr (Equiv.funUnique Unit _).symm).exists_congr fun x => ?_) mem_sup_image.symm), ?_⟩
  · simp [Filling.Stokes.directSum₄, funext_iff, Unique.forall_iff, Bop.toMap, Function.comp_def]; rfl
  · ext; simp [Filling.Stokes.Ring.Matrix.goal, Filling.Stokes.directSum₄, Unique.forall_iff, Function.comp_def]

omit [Fintype κ] in
theorem near_row {f : 𝔣.Row} {a i X θ η} (p : 0 ≤ θ) (l : X ≤ (Y i).frame (𝔣.deg none a))
    (h : apart (f.image ((𝒜.rep i).map sub) ((𝒜.lattice i).cut θ).top a ⊔ ((𝒜.lattice i).cut θ).bot _) (lat X ⊔ ((𝒜.lattice i).cut θ).bot _) ≤ θ * ((Y i).unit * η)) :
    𝒜.Near (ofBlock (row f a)) i (.sigma fun _ => X) θ η := by
  have e : (𝒜.map (ofBlock (row f a)) i).act (ball 0) = .sigma fun _ => f.image ((𝒜.rep i).map sub) ((𝒜.lattice i).cut θ).top a := by
    rw [act_ofBlock]; ext
    exact mem_image_blockMap.trans (.trans (by simp only [Unique.forall_iff]) (Lin.Sub.mem_sigma.trans (Unique.forall_iff.trans mem_sup_image)).symm)
  have k {M} (N) (l : M ≤ lat ((Y i).frame (𝔣.deg none a))) : ValuedField.len (.sigma fun _ : Unit => M) ((Lin.Sub.sigma fun _ => N) ⊔ ball θ) ≤
      ValuedField.len (M ⊔ ((𝒜.lattice i).cut θ).bot (𝔣.deg none a)) (N ⊔ ((𝒜.lattice i).cut θ).bot _) := by
    rw [← sigma_ball, ← sigma_sup, len_sigma _ _ fun _ => l.trans_within (by within), Fintype.sum_unique, len_sup_of_le le_sup_right]
    exact len_mono_right _ (sup_le_sup_left ((twist_lat ..).trans_le (by simp [abs_of_nonneg p])) _) (l.trans_within ⟨_, le_sup_right⟩)
  rw [Near, e, show lat (.sigma fun _ : Unit => X) = .sigma fun _ => lat X by rw [lat, hom_sigma, ← sigma_ball]; ext; simp [lat, forall_and, -sigma_ball]]
  exact (add_le_add (k _ (f.image_le (𝒜.lattice i).stable a)) (k _ (lat_mono l))).trans (h.trans_eq (by ring))

omit [Fintype κ] in
theorem strict_row {Q : 𝒜.Module} {f g : 𝔣.Row} {q θ a e s} (h : ∀ k D, twist θ (Q.step q k D) ≤ Q.step q (k + 1) D)
    (x : Q.len (ofBlock (row g a)) q 0 s ≤ ∑ k ∈ range s, Q.len (ofBlock (row f a)) q k (k + 1) + e ∧ ∑ k ∈ range s,
      ValuedField.len ((ofBlock (row f a)).image Q.value (Q.step q k)) ((ofBlock (row g a)).image Q.value (Q.step q 0) ⊔ (ofBlock (row f a)).goal (Q.step q (k + 1))) ≤ e) :
    f.Strict g (Q.chain q h) s a e := by
  have k (f : 𝔣.Row) (k l) : Q.len (ofBlock (row f a)) q k l = _ := congrArg₂ ValuedField.len (image_row Q f a (Q.step q k)).1 (image_row Q f a (Q.step q l)).2
  simpa only [k, image_row] using! x

variable [Finite ι] [NeZero r]

variable (n ι κ r W) in
set_option maxHeartbeats 600000 in
theorem exists_stokes : ∃ (U : ℕ) (Γ : ℝ), ∀ {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {𝒜 : Annulus Y}, 𝒜.DeepStokes → ∀ ε > 0,
    ∃ η > 0, ∀ {α : Type} [Fintype α] [DecidableEq α] {A : Nets κ r} {S : ι → A.Parts} {ν} {F : Functional S ν W} {𝔣 : Shape 𝒜.degrees A α} (f : ℕ → Bool → 𝔣.Row)
    {X : ∀ _, _} {N : ∀ i, Piece (K i) S}, (∀ i, (N i).Quotient (𝔣.rep (𝒜.rep i)) (X i)) → (∀ i a, X i true a ≤ (Y i).frame (𝔣.deg none a)) →
    F.IsLong → (∀ j, ∃ δ > 0, 𝔣.φ (S j).ϖ = 𝒜.pw δ) →
    (∀ θ k, (f θ false).form k = 0 ∨ (f θ false).form k = (f θ true).form k) → ∀ v > 0, (∀ a ∈ window κ U, ∑ k, (𝔣.deg k a).1.volume ≤ v) →
    (∀ a ∈ window κ U, ∀ i b, ∀ᶠ θ : ℕ in atTop, letI T := (𝒜.lattice i).cut θ
      apart ((f θ b).image ((𝒜.rep i).map sub) T.top a ⊔ T.bot _) (lat (X i b a) ⊔ T.bot _) ≤ θ * ((Y i).unit * (η * v))) →
    ∀ y ≥ ε * v, (∀ i, (N i).defect U < (Y i).unit * y) → |(N 0).number F / (Y 0).unit - (N 1).number F / (Y 1).unit| ≤ Γ * y := by
  obtain ⟨C, chain⟩ := Shape.exists_chain ι κ r W
  obtain ⟨V, near⟩ := Functional.eventually_near.{1} ι κ r W
  obtain ⟨D, deep⟩ := Piece.exists_deep ι κ r W (C + V)
  generalize (D * (1 + 2 * #(window κ D)) + W : ℝ) = Δ at deep
  let Γ : ℝ := (W + 1) * C * (Δ + 1 + 6 * #(window κ C)) + (V * Δ + 1) + Δ
  refine ⟨C + (D + W), 2 * Γ, fun {K _ _ Y 𝒜} stokes ε pε => ?_⟩
  obtain ⟨η, pη, stokes⟩ := stokes (Bool × window κ C) ε pε
  refine ⟨min η ε, lt_min pη pε, fun {α _ _ A S ν F 𝔣} f X N g sub_le long pw mask v pv size close y ly def_le => ?_⟩
  have py := (mul_pos pε pv).trans_le ly
  have pu (i) := (Y i).unit_pos
  have le {L σ} [∀ a, Finite (σ a)] (R : Lifting.Rep L 𝒜.degrees σ) (θ) : (f θ false).image R ≤ (f θ true).image R := fun _ _ => sup_mono_fun fun k _ => by
    have z (a b) : R.act a b 0 = 0 := by simpa using R.act_add (zero_mem (𝒜.degrees.hom a b)) (zero_mem _)
    obtain e | e := mask θ k <;> simp [e, z]
  obtain ⟨θ, p, close, deep⟩ := ((eventually_gt_atTop 0).and ((eventually_forall_ge_atTop.2 ((eventually_all_finset _).2 fun a m =>
    eventually_all.2 fun i => eventually_all.2 (close a m i))).and (tendsto_natCast_atTop_atTop.eventually (eventually_all.2 fun i =>
      deep (g i) long _ ((defect_le_defect _ le_add_self).trans_lt (def_le i)))))).exists
  replace p : (0 : ℝ) < θ := Nat.cast_pos.2 p
  let M (i) := (f θ true).pair (f θ false) ((𝒜.lattice i).cut θ)
  replace deep (i) := deep i (𝔣.pair ((𝒜.lattice i).cut θ)) (M i) (fun a => ⟨lat_mono (sub_le i a), lat_le_ball _, by simp only [abs_of_pos p]⟩)
    (Shape.Row.top_le _ _ _) le_sup_right fun a m => by
      have := pu i
      simp only [M, Pi.sup_apply, ← sup_assoc, fun X => sup_eq_left.2 (le ((𝒜.rep i).map sub) θ X a)]
      constructor <;> exact (close θ le_rfl a (window_le (by omega) m) i _).trans (by grw [min_le_right, ly])
  choose δ pδ pw using pw
  obtain ⟨k, big⟩ := (eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_ge_atTop (θ / δ j)).exists
  let B := (f θ true).block (f θ false)
  have t (i) : Tendsto (fun (ρ : 𝒜.degrees.Block → ℝ) m => (Y i).unit * (ρ (B m) - ρ (B (Shape.zero m)))) (𝓝 fun m => 𝒜.len (ofBlock m) i θ) (𝓝 (M i).mod.ranks) :=
    Continuous.tendsto' (by fun_prop) _ _ (funext fun m => by simp only [M, B, Shape.Row.ranks_pair, 𝒜.ranks_cut p.le, mul_sub])
  obtain ⟨⟨I, ζ⟩, cont, pζ⟩ := ((eventually_all.2 fun i => eventually_pi_near ((t i).eventually (near F (M i).mod k C _ (mul_pos (pu i) (mul_pos p py))))).and
    (eventually_mem_nhdsWithin.prod_inr _)).exists
  obtain ⟨s, ps, stokes⟩ := ((eventually_gt_atTop 0).and (stokes θ p _ ((I.finite_toSet.image ofBlock).union
    (Set.finite_range fun j : Bool × window κ C => ofBlock (row (f θ j.1) j.2))) ζ pζ)).exists
  obtain ⟨Q, μ, rfl, L, strict⟩ := stokes (fun j => ⟨ofBlock (row (f θ j.1) j.2), α, fun k => 𝔣.deg k j.2, .of fun _ => (f (s * θ) j.1).form, fun _ => (𝔣.deg ..).2,
    fun _ k => (f (s * θ) j.1).mem k j.2⟩) v pv fun ⟨b, a, m⟩ => by
      replace m := window_le (Nat.le_add_right C (D + W)) m
      have e : (ofBlock (row (f θ b) a)).size ≤ v := by simpa [Filling.Stokes.Ring.Matrix.size, add_comm] using size a m
      have k (i t) (l : θ ≤ t) := near_row (η := η * v) t.cast_nonneg (show X i b a ≤ _ by cases b; exacts [((g i).le a).trans (sub_le i a), sub_le i a])
        ((close t l a m i b).trans (by have := pu i; grw [min_le_left]))
      have k' (i) := k i (s * θ) (Nat.le_mul_of_pos_left θ ps)
      rw [Nat.cast_mul] at k'
      exact ⟨.inr ⟨_, rfl⟩, e, e, fun i => ⟨.sigma fun _ : Unit => X i b a, k i θ le_rfl, k' i⟩⟩
  have small (j a X) : ((𝔣.rep Q.rep).act a a (S j).ϖ).act X ≤ twist (δ j) (((𝔣.rep Q.rep).act a a 1).act X) := by
    simp only [pw, Q.value_power, map_one, act_one]; exact (act_scalarMap ..).le
  have pμ := L.mass_pos
  have key (q) : |F ((f (Q.steps * θ) true).pair (f (Q.steps * θ) false) ((Q.chain q (L.twist_le q)).total Q.steps)).mod.ranks -
      ∑ j ∈ range Q.steps, μ * (θ * (N q).number F / (Y q).unit)| ≤ Q.steps * μ * Γ * (θ * y) := by
    let X := Q.chain q (L.twist_le q)
    let P (j) := ((f θ true).pair (f θ false) (X.layer j)).mod
    have layer (j) (l : j ∈ range Q.steps) : |F (P j).ranks - μ * (θ * (N q).number F / (Y q).unit)| ≤ μ * ((V * Δ + 1 + Δ) * (θ * y)) ∧
        A.defect C (P j) ≤ μ * ((Δ + 1) * (θ * y)) := by
      have pu := pu q
      have e : (P j).ranks = (μ / (Y q).unit) • fun m => (Y q).unit * ((X.layer j).mod.ranks (B m) / μ - (X.layer j).mod.ranks (B (Shape.zero m)) / μ) := by
        ext m; rw [Shape.Row.ranks_pair, Pi.smul_apply, smul_eq_mul]; field_simp; rfl
      obtain ⟨a, b⟩ := cont q (fun m => (X.layer j).mod.ranks m / μ) (fun m k => by
        rw [Q.ranks_chain, div_sub' pμ.ne', abs_div, abs_of_pos pμ, div_le_iff₀ pμ]; exact L.near q j (mem_range.1 l) _ (.inl ⟨m, k, rfl⟩)) _ _ (div_pos pμ pu)
        (fun s => Rep.Pair.act_pow (R := 𝔣.rep Q.rep) _ (pδ s) (small s) (big s) fun a =>
          (twist_le_twist le_rfl ((f θ true).top_le (f θ false) (X.layer j) a)).trans (le_sup_of_le_right (X.twist_le j _))) e
      have d := le_of_add_le_of_nonneg_right (deep q) (abs_nonneg _)
      rw [e, F.smul, ← mul_comm_div, ← mul_sub, abs_mul, abs_of_pos (div_pos pμ pu)]
      grw [abs_sub_le _ (F (M q).mod.ranks), a, b, le_of_add_le_of_nonneg_left (deep q) (A.defect_nonneg ..), defect_le_defect _ (Nat.le_add_left V C),
        defect_le_defect _ (Nat.le_add_right C V), d]
      constructor <;> apply le_of_eq <;> field_simp
    grw [abs_sub_le _ (∑ j ∈ range Q.steps, F (P j).ranks), ← sum_sub_distrib, abs_sum_le_sum_abs, sum_le_sum fun j l => (layer j l).1,
      chain (f θ) (f (Q.steps * θ)) (e := ε * v * θ * (Q.steps * μ)) X Q.steps long ⟨fun j => ⟨_, pδ j, small j⟩⟩ p.le (le _ _) (le _ _) fun b a m =>
        strict_row (f := f θ b) (g := f (Q.steps * θ) b) (a := a) (L.twist_le q) (strict q (b, ⟨a, m⟩)), sum_le_sum fun j l => (layer j l).2, ly.le]
    simp only [sum_const, card_range, nsmul_eq_mul, Γ]; linarith
  have e : (Q.chain 0 (L.twist_le 0)).total Q.steps = (Q.chain 1 (L.twist_le 1)).total Q.steps := by simp [Q.top, Q.bot]
  have a := abs_le.1 (key 0)
  have b := abs_le.1 (key 1)
  have pc := mul_pos (mul_pos (Nat.cast_pos.2 ps) pμ) p
  rw [e] at a; rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc] at a b
  refine abs_le.2 ⟨le_of_mul_le_mul_left ?_ pc, le_of_mul_le_mul_left ?_ pc⟩ <;> linarith

end Annulus
end SteinbergForms.Filling
