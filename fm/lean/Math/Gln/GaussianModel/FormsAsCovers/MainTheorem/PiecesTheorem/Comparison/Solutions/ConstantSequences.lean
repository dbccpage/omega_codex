import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Solutions.LosTheorem
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.PolynomialCountKey
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.ScalarJets

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Products.Lat (unit unit_mem)
open Fintype (card)

local notation "I" => ℕ × ℕ × ℕ
variable {F P α β γ ι : Type} [OpField F] [Divisors P] {d n₀ : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H}
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] {u v w θ : ℝ × ℝ} {μ : ℝ} {x z : Up F} {R : T.Trivial L}

theorem Degrees.sub_mem (D : Degrees H) {y} (m : y ∈ Y.wideSec (D.deg u)) (l : v + u ≤ w) : y ∈ Y.wideSec ↑(D.deg w - D.deg v) :=
  map_sub D.deg .. ▸ wideSec_mono (D.mono (le_sub_iff_add_le'.2 l)) m

theorem Degrees.one_wide (D : Degrees H) : 1 ∈ Y.wideSec (D.deg 0) := Y.wide.one (D.nonneg le_rfl)

omit [Serves Y.C F] in
private theorem hom_move {K : Type} [OpField K] (φ : K →ₒ F) (J) (x : K) : φ (QuaternionForms.move J x) = QuaternionForms.move J (φ x) := by apply QuaternionForms.map_move; exact φ.map_smul'

theorem exists_divisor {K : Type} [OpField K] (a : ι → K) : ∃ e : K, ‖e‖ ≤ ∑ i, ‖a i‖ ∧ ∀ i, e ∣ a i := by
  suffices ∀ s : Finset ι, ∃ e : K, ‖e‖ ≤ ∑ i ∈ s, ‖a i‖ ∧ ∀ i ∈ s, e ∣ a i by simpa using this .univ
  refine Finset.cons_induction ⟨0, by simp⟩ fun i s _ ⟨e, l, h⟩ => (exists_gcd (a i) e).imp fun _ ⟨p, q, k⟩ => ?_
  exact ⟨by rw [Finset.sum_cons]; linarith, (Finset.forall_mem_cons ..).2 ⟨⟨_, p.symm⟩, fun j m => dvd_trans ⟨_, q.symm⟩ (h j m)⟩⟩

theorem exists_moved_sec {J : Site ↪ Site} {Z} (off : Disjoint (.range J) Z) {D} {s : Y.Ring} (m : s ∈ Y.all.sec D) :
    ∃ t ∈ Y.all.sec D, Y.fn t = QuaternionForms.move J (Y.fn s) ∧ Lies Zᶜ t := by
  obtain ⟨g, e⟩ := exists_move_eq J s
  exact ⟨QuaternionForms.move J s, e ▸ Y.hasSwaps.copy g m, (by apply QuaternionForms.map_move; intros; apply fn_smul), lies_off off s⟩

namespace NearSectionPair.Trivial

omit [Serves Y.C F] in
theorem Jets.apply {y} (j : R.Jets u (Free.act L · · y) z) (m : y ∈ Y.wideSec (T.deg u)) (p : 0 ≤ v) (l : v + u ≤ w) (ξ) :
    R.κ w (Free.act L (T.deg v) (T.deg w) y ξ) = z • R.κ v ξ := by
  rw [← one_mul y, ← Free.act_act L (T.sub_mem m le_rfl) (NearSectionPair.one_mem (T.mono l))]
  exact ((R.jets_one (sub_nonneg.2 l)).2 (add_nonneg p j.1) (add_sub_cancel ..) _).trans ((one_smul ..).trans (j.2 p rfl ξ))

theorem commute_of_apart {c : Y.C} {x : α → F} : c ⫫ x → ∀ k, Commute (emb _ F c) (x k) | ⟨Z, a, b⟩, k => Apart.commute ⟨Z, (emb _ F).lies_iff.2 a, b.apply k⟩

theorem Jets.square {y} {D : ℝ} (j : R.Jets u (Free.act L · · y) z) (even : T.IsEven L) (m : y ∈ Y.wideSec (T.deg u)) (off : Lies T.reservedᶜ y) (l : u ≤ (D, D)) :
    (R.standard even).Jets D y z := Jets.standard even ⟨j.1.trans l, fun v _ p e => j.apply m p ((add_le_add_right l v).trans e.le)⟩ (wideSec_mono (T.mono l) m) off

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.IsMonomial.jets_eq {φ : X.E n₀} {c : Subring.center Y.Ring} (m : T.IsMonomial φ x) (h : T.IsEven L) (big : 0 < X.vol (T.deg 1)) (w0 : v ∈ Set.Icc 0 u)
    (sec : c.1 ∈ Y.all.sec ((X.val n₀ · φ) + T.deg v))
    (le : c.1 ∈ Y.all.sec (T.deg u)) (j : R.Jets u (Free.act L · · (Y.steady c)) z) : ∃ ν, S.IsPoly v ν ∧ QuaternionForms.move T.free x * ν = z := by
  obtain ⟨g, e⟩ := exists_move_eq T.free x
  obtain ⟨w, same⟩ : ∃ w : Y.flat.Fnˣ, w.1 = up T.ι (QuaternionForms.move T.free x) := (m.isUnit.map (moveHom T.free)).map (up T.ι)
  have mem : w.1 ∈ Y.wideSec (X.val n₀ · φ) := by rw [same, e, map_smul]; exact smul_mem_wideSec (Divisors.unit_mem (X.unit n₀ φ)) g m.mem
  have off : Lies T.reservedᶜ w.1 := same ▸ (up T.ι).lies_iff.2 (lies_off T.off_free x)
  have fixed : Lies T.reservedᶜ (Y.steady c) := .of_fixed fun g => by rw [steady_apply, ← seq_smul]; exact congrArg _ (funext fun _ => smul_center ..)
  have far := (lying Y.flat.Fn _).mul_mem (off.of fun g e => w.eq_inv_of_mul_eq_one_left (by rw [← e, ← smul_mul', w.mul_inv, smul_one])) fixed
  have narrow : w⁻¹.1 * Y.steady c ∈ Y.wideSec (T.deg v) := wideSec_mono (fun _ => by simp) (Y.wide.mul (inv_mem_wideSec mem) (steady_mem sec))
  obtain ⟨ν, k⟩ : ∃ ν, R.Jets v (Free.act L · · (w⁻¹.1 * Y.steady c)) ν := by
    obtain ⟨s, on, eq⟩ := exists_rep (F := Y.Fn) T.off_free.subset_compl_right far
    obtain ⟨r, same, t⟩ := (mem_wideSec (T.isConvex w0.1)).1 narrow
    rw [← eq] at narrow same ⊢
    refine R.jets_near w0.1 narrow (fun ε p => ((nearby_congr t (mk₃_eq_iff.1 same)).eventually (Y.nearby_cleared (T.isConvex w0.1) (T.isConvex (v := (ε, ε)) ⟨p.le, p.le⟩) ?_ p)).mono
      fun _ h => by rwa [Set.range_const, map_add]) on
    rw [show (ε, ε) = ε • (1 : ℝ × ℝ) by ext <;> simp, map_smul, Submodule.coe_smul, X.vol_smul (T.isConvex zero_le_one) p.le]; positivity
  obtain ⟨D, l⟩ : ∃ D : ℝ, u ≤ (D, D) := exists_ge_ge u.1 u.2
  have pos : 0 ≤ D := j.1.1.trans l.1
  have one := k.square h narrow far (w0.2.trans l); have two := j.square h (steady_mem le) fixed l
  obtain rfl := one.mul_eq two pos m.mirrored (lies_off T.off_free x) (same ▸ w.mul_inv_cancel_left _)
  exact ⟨ν, k.poly, rfl⟩

theorem Jets.isUnit {y : Subring.center Y.Ring} (j : R.Jets u (Free.act L · · (Y.steady y)) z) (even : T.IsEven L) (m : y.1 ∈ Y.all.sec (T.deg u)) (unit : IsUnit y) : IsUnit z := by
  obtain ⟨D, l⟩ : ∃ D : ℝ, u ≤ (D, D) := exists_ge_ge u.1 u.2
  exact isUnit_iff_rank.2 <| (Laurent.rank_le_one _).antisymm <| (isUnit_iff_rank.1 ((unit.map (Subring.subtype _)).map Y.steady)).ge.trans <|
    (j.square even (steady_mem m) (.of_fixed fun g => by rw [steady_apply, ← seq_smul]; exact congrArg _ (funext fun _ => smul_center ..)) l).le_norm (j.1.1.trans l.1)

variable (even : T.IsEven L) (fixed : ∀ x, x ∈ S.fixedElements T.reserved)
include even fixed

theorem norm_sum_le {D : ℝ} (pos : 0 ≤ D) {s : α → Y.flat.Fn} {z : α → Up F} (j : ∀ k, R.Jets (D, D) (Free.act L · · (s k)) (z k)) (m : ∀ k, s k ∈ Y.wideSec (T.deg (D, D)))
    (off : ∀ k, Lies T.reservedᶜ (s k)) (x : α → F) : ‖∑ k, still T.free (x k) * z k‖ ≤ card α * ‖∑ k, up T.ι (still T.free (x k)) * s k‖ := by
  classical
  cases isEmpty_or_nonempty α; · simp
  have const (c : Y.C) : ∃ a : Y.flat.C, Lies T.reservedᶜ a ∧ still T.free (emb _ F c) = emb _ _ a ∧ up T.ι (emb _ _ a) = emb _ Y.flat.Fn a :=
    ⟨mk₃ fun _ => QuaternionForms.move T.free c, lies_mk₃ fun _ => lies_off T.off_free c, Eq.trans (by simp only [still_apply, hom_move]) (emb_mk₃ (K := Y.C) _).symm, T.up_emb _⟩
  have jets (c : α → Y.C) : (R.standard even).Jets D (∑ k, up T.ι (still T.free (emb _ F (c k))) * s k) (∑ k, still T.free (emb _ F (c k)) * z k) := by
    choose a on e e' using (const <| c ·)
    have mem (k) : emb _ Y.flat.Fn (a k) * s k ∈ Y.wideSec (T.deg (D, D)) := by simpa using! Y.wide.mul (T.emb_mem (a k)) (m k)
    simp only [e, e']
    refine Jets.standard even ⟨⟨pos, pos⟩, fun v w p e ξ => ?_⟩ (sum_mem fun k _ => mem k) (sum_mem (S := lying _ _) fun k _ => mul_mem ((emb _ Y.flat.Fn).lies_iff.2 (on k)) (off k))
    refine (congrArg (R.κ w) (act_sum L (fun k => T.sub_mem (mem k) e.le) ξ)).trans ((map_sum (R.κ w) ..).trans (.trans (Finset.sum_congr rfl fun k _ => ?_) (Finset.sum_smul ..).symm))
    rw [← Free.act_act L (T.sub_mem (m k) e.le) (T.sub_mem (T.emb_mem _) (add_zero w).le), mul_smul, ← (j k).2 p e]
    exact (R.jets_const (on k)).2 (e ▸ add_nonneg p (j k).1) (add_zero w) _
  have single (x : F) {τ z} (h : (R.standard even).Jets D τ z) : ‖still T.free x * z‖ ≤ ‖up T.ι (still T.free x) * τ‖ := le_of_forall_pos_le_add fun ε p => by
    obtain ⟨y, ⟨on, agrees⟩, near⟩ := Exchange.mem_fixedElements.1 (fixed x) _ T.off_free _ (half_pos p)
    have sub : T.reservedᶜ ⊆ S.Bᶜ := Set.compl_subset_compl.2 fun _ m => .inl (.inr m)
    have key := h.norm_le (jets 0) pos (Exchange.isMirrored (T.off_free.subset_compl_right.trans sub) (on.mono sub) agrees) on
    have a := (norm_sub_norm_le (still T.free x * z) (y * z)).trans (sub_mul _ y z ▸ Laurent.rank_mul_le_left ..)
    have b := (norm_sub_norm_le (up T.ι y * τ) (up T.ι (still T.free x) * τ)).trans (sub_mul (up T.ι y) _ τ ▸ Laurent.rank_mul_le_left ..)
    rw [← map_sub, OpHom.rank_map, norm_sub_rev] at b
    simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, sub_zero] at key; linarith
  obtain ⟨e, W, -, -, tot, -, apart⟩ := Mx.exists_full (k := Y.C) (ι := α) x
  have row (l k) : (∑ i, x i * emb _ F (W.inj l * W.proj i)) * emb _ F (W.inj k * W.proj l) = emb _ F (W.inj l * W.proj l) * x k := by
    simp only [Finset.sum_mul, mul_assoc, ← map_mul]; simp only [← mul_assoc (W.proj _)]
    rw [Fintype.sum_eq_single k fun _ n => by simp [W.proj_inj_of_ne n], W.proj_inj, W.mul_proj, map_mul]
    exact ((commute_of_apart (apart l).1 k).mul_left (commute_of_apart (apart l).2 k)).symm
  have each (l) := single (∑ i, x i * emb _ F (W.inj l * W.proj i)) (jets (W.inj · * W.proj l))
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul (up T.ι), ← map_mul (still T.free), row] at each
  simp only [map_mul (up T.ι), map_mul (still T.free), mul_assoc, ← Finset.mul_sum] at each
  have := norm_sum_le_of_le .univ fun l _ => (each l).trans (Laurent.rank_mul_le_right ..)
  rwa [← Finset.sum_mul, ← map_sum, ← map_sum, tot, map_one, map_one, one_mul, Finset.sum_const, nsmul_eq_mul] at this

variable (R θ) in
def Kills (Q : Boxed Y.C F) (y : Y.Ring) : Prop := ∀ ⦃z⦄, R.Jets θ (Free.act L · · (Y.steady y)) z → ∀ δ > 0, ∃ h : I → F, (∀ q, Q.Vanishes (h q) δ) ∧
  ∀ ⦃v x⦄, x ∈ S.upTo v → ∃ t ∈ Q.vecs, z • x = mk₃ h • t

variable (L) in
def _root_.FormsAsCovers.Summit.Prime.Yoneda.inSums (y y' : Y.flat.Fn) (z : γ → ι → α → β → Y.flat.Fn) (a b c s t : Deg H) : Submodule Y.flat.Cᵐᵒᵖ (α → L.mod.obj a) :=
  ⨅ g, ((⨆ i, (blocks (Free.act L s t <| z g i · ·)).range.comap (onEach α L b t y')) ⊔ (onEach α L c b y).range).comap (onEach α L a b 1)

set_option maxHeartbeats 1000000 in
theorem steady_le [DecidableEq α] {Q : Boxed Y.C F} (bal : S.IsBalanced Q μ) {y y' : Subring.center Y.Ring} {b c s t θ' : ℝ × ℝ} {D : ℝ} (kills : R.Kills θ Q y) (unit : IsUnit y')
    (my : y.1 ∈ Y.all.sec (T.deg θ)) (my' : y'.1 ∈ Y.all.sec (T.deg θ')) {z : γ → ι → α → β → Y.Ring} (mz : ∀ g i k l, z g i k l ∈ Y.all.sec (T.deg (D, D)))
    (π : γ → ι → Matrix α α Q.ring) (p₁ : 0 < v.1) (p₂ : 0 < v.2) (pos : 0 ≤ c ∧ 0 ≤ s ∧ 0 ≤ θ ∧ 0 ≤ θ' ∧ 0 ≤ D) (le : v ≤ b ∧ c + θ ≤ b ∧ b + θ' ≤ t ∧ s + (D, D) ≤ t) :
    Rk (inSums L (Y.steady y) (Y.steady y') (Y.steady <| z · · · ·) (T.deg v) (T.deg b) (T.deg c) (T.deg s) (T.deg t)) ⊥ ≤
      .ofReal (((Rk (⨅ g, ⨆ i, Mx.img ((π g i).map Q.ρ)) ⊥).toReal + card α * (v.2 / μ) + card γ * (card α *
        ∑ p : γ × ι × α × β, card α * ‖∑ k, T.ι ((1 - π p.1 p.2.1) p.2.2.1 k).1 * Y.fn (z p.1 p.2.1 k p.2.2.2)‖)) / weight μ v) := by
  obtain ⟨c0, s0, θ0, θ1, D0⟩ := pos
  have v0 : 0 ≤ v := ⟨p₁.le, p₂.le⟩; have b0 := v0.trans le.1
  obtain ⟨o, conj⟩ := exists_mover Y.C T.free ((Set.countable_range fun p : γ × ι × α × β => Y.fn (z p.1 p.2.1 p.2.2.1 p.2.2.2)).union
    (Set.countable_range fun p : γ × ι × α × α => T.ι (π p.1 p.2.1 p.2.2.1 p.2.2.2).1))
  obtain ⟨ϑ, ϑ', wide, wide', inv, eq⟩ : ∃ ϑ ϑ' : Y.flat.Fn, ϑ ∈ Y.wideSec (T.deg 0) ∧ ϑ' ∈ Y.wideSec (T.deg 0) ∧ ϑ' * ϑ = 1 ∧ ϑ = mk₃ fun _ => emb _ _ o⁻¹.1 :=
    ⟨_, _, T.emb_mem (mk₃ fun _ => o⁻¹.1), T.emb_mem (mk₃ fun _ => o.1), by simp only [← map_mul, Pi.mul_def, o.mul_inv, ← Pi.one_def, map_one], emb_mk₃ _⟩
  let Φ (v) := R.κ v ∘ₗ PermutationTwist.map (K := Up Y.C) S.γ (Free.act L (T.deg v) (T.deg v) ϑ)
  have mem {v} (p : 0 ≤ v) (ξ) : Φ v ξ ∈ S.upTo v := (R.range p).le ⟨_, rfl⟩
  have acts {u} {y y' : Y.Ring} {z} (j : R.Jets u (Free.act L · · (Y.steady y')) z) (m : y ∈ Y.all.sec (T.deg u)) (m' : y' ∈ Y.all.sec (T.deg u))
      (e : ϑ * Y.steady y = Y.steady y' * ϑ) {v w} (p : 0 ≤ v) (l : v + u ≤ w) (ξ) : Φ w (Free.act L (T.deg v) (T.deg w) (Y.steady y) ξ) = z • Φ v ξ :=
    .trans (congrArg (R.κ w) ((Free.act_act L (T.sub_mem (steady_mem m) l) (T.sub_mem wide (add_zero w).le) ξ).trans
      (e ▸ (Free.act_act L (T.sub_mem wide (add_zero v).le) (T.sub_mem (steady_mem m') l) ξ).symm))) (j.apply (steady_mem m') p l _)
  have central (y : Subring.center Y.Ring) := Subring.mem_center_iff.1 (steadyCenter y).2
  choose z' mz' fn off using fun g i k l => exists_moved_sec T.off_free (mz g i k l)
  choose Z jZ using fun g i k l => R.jets_seq (u := (D, D)) (s := fun _ => z' g i k l) ⟨D0, D0⟩ (fun _ => mz' ..) (lies_pi.2 fun _ => off ..)
  obtain ⟨W, jW⟩ := R.jets_seq (s := fun _ => y.1) θ0 (fun _ => my) (.of_fixed fun _ => funext fun _ => smul_center ..)
  obtain ⟨W', jW'⟩ := R.jets_seq (s := fun _ => y'.1) θ1 (fun _ => my') (.of_fixed fun _ => funext fun _ => smul_center ..)
  obtain ⟨W', rfl⟩ := jW'.isUnit even my' unit
  have comm (g i k l) : Commute W'⁻¹.1 (Z g i k l) := .units_inv_left <| jW'.commute (jZ g i k l) <| by
    rintro a _ rfl ξ
    have x := steady_mem my'; have y := steady_mem (mz' g i k l)
    exact (Free.act_act L (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left]) ξ).trans <| .trans (congrArg (Free.act L _ _ · ξ) (central y' _))
      (Free.act_act L (by rwa [add_sub_cancel_left]) (by rwa [add_right_comm, add_sub_cancel_left]) ξ).symm
  obtain ⟨e, small, dvd⟩ := exists_divisor fun p : γ × ι × α × β => ∑ k, still T.free ((1 - π p.1 p.2.1) p.2.2.1 k).1 * Z p.1 p.2.1 k p.2.2.2
  replace small : ‖e‖ ≤ ∑ p : γ × ι × α × β, card α * ‖∑ k, T.ι ((1 - π p.1 p.2.1) p.2.2.1 k).1 * Y.fn (z p.1 p.2.1 k p.2.2.2)‖ := small.trans <| Finset.sum_le_sum fun p _ =>
    (norm_sum_le even fixed D0 (jZ _ _ · _) (fun _ => steady_mem (mz' ..)) (fun _ => lies_mk₃ (a := fun _ => Y.fn _) fun _ => (congrArg (Lies _) (fn ..)).mpr (lies_off T.off_free _)) _).trans_eq <| congrArg _ <|
      .trans (congrArg _ (by simp only [map_sum, map_mul, still_apply, seq_apply, fn, up_mk, hom_move])) (norm_still T.free _)
  let Ψ : PermutationTwist S.γ (α → L.mod.obj (T.deg v)) →ₗ[(Up Y.C)ᵐᵒᵖ] α → AmbientSpace Y.C F := ⟨⟨fun ξ k => Φ v (ξ k), fun _ _ => funext fun _ => (Φ v).map_add ..⟩, fun c ξ => funext fun k => (Φ v).map_smul c (ξ k)⟩
  rw [← PermutationTwist.Rk_sub S.γ, ← Rk.map_eq (f := Ψ) (Function.Injective.comp_left (g := Φ v) ((R.injective v0).comp (Function.LeftInverse.injective (g := Free.act L _ _ ϑ') fun ξ =>
    (Free.act_act L (T.sub_mem wide (add_zero v).le) (T.sub_mem wide' (add_zero v).le) ξ).trans (by rw [inv]; exact Free.act_one L ξ))))]
  refine (Rk.anti_right bot_le).trans (Rk_le_of_finite fun n x m => ?_)
  choose ξ m eξ using m
  have upTo (j k) : x j k ∈ S.upTo v := eξ j ▸ mem v0 (ξ j k)
  have fin := (Rk.mono (X := .span _ (.range x)) (X' := .pi .univ fun _ => S.upTo v) (Y := ⊥) (Y' := .pi .univ fun _ => ⊥)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j k _ => upTo j k)) (by simp)).trans_lt (b := _) (c := ⊤) (by simp only [Rk.pi, S.Rk_upTo]; exact ENNReal.sum_lt_top.2 (by simp))
  refine (ENNReal.ofReal_toReal fin.ne).ge.trans (ENNReal.ofReal_le_ofReal ((le_div_iff₀' (weight_pos bal.pos p₁ p₂)).2 (le_of_forall_pos_le_add fun ε p => ?_)))
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt p (card γ * card α)
  obtain ⟨h, tiny, kills⟩ := kills jW δ δ0
  let B (g) : Matrix α (ι × α) Q.ring := .of fun a p => ⟨_, Q.move_mem T.free (π g p.1 a p.2).2⟩
  have same : (Rk (⨅ g, Mx.img ((B g).map Q.ρ)) ⊥).toReal ≤ (Rk (⨅ g, ⨆ i, Mx.img ((π g i).map Q.ρ)) ⊥).toReal := by
    refine ENNReal.toReal_mono (Rk_pi_ne_top _ _) ((Rk.map_eq (f := DistribSMul.toLinearMap Q.Rᵐᵒᵖ (α → Q.R) (Q.ρ (Q.const o)))
      ((o.isUnit.map Q.const).map Q.ρ).smul_bijective.1 _ _).ge.trans (Rk.mono (le_iInf fun g => Submodule.map_le_iff_le_comap.2 (iInf_le_of_le g (Mx.img_le.2 fun p => ?_))) bot_le))
    refine Submodule.mem_iSup_of_mem p.1 ⟨Pi.single p.2 (Q.ρ (Q.const o)), funext fun a => ?_⟩
    simpa [Mx.lin_apply] using congrArg Q.ρ (show π g p.1 a p.2 * Q.const o = Q.const o * B g a p from Subtype.ext <| T.ι.injective <| by
      simpa [B, T.const, QuaternionForms.map_move] using (conj _ (.inr ⟨(g, p.1, a, p.2), rfl⟩)).symm)
  refine (bal.Rk_le p₁ p₂ B δ0.le tiny e x upTo fun g j => ?_).trans (by grw [same, small]; linarith)
  obtain ⟨_, m, _, ⟨ξ', rfl⟩, sum⟩ := Submodule.mem_sup.1 ((Submodule.mem_iInf (R := Y.flat.Cᵐᵒᵖ) (M := α → L.mod.obj (T.deg v)) _).1 (m j) g)
  obtain ⟨ζ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) _ _).1 (by simpa only [Finset.mem_univ, iSup_pos] using m :
    _ ∈ ⨆ i ∈ Finset.univ, (blocks (Free.act L (T.deg s) (T.deg t) <| Y.steady <| z g i · ·)).range.comap (onEach α L (T.deg b) (T.deg t) (Y.steady y')))
  choose τ eτ using (ζ · |>.2)
  have val (i k) : Φ b ((ζ i).1 k) = ∑ l, Z g i k l • W'⁻¹.1 • Φ s (τ i l) := by
    have := (acts jW' my' my' (central ..) b0 le.2.2.1 _).symm.trans ((congrArg (Φ t) ((congrFun (eτ i) k).symm.trans (blocks_apply ..))).trans (map_sum ..))
    rw [← inv_smul_smul W' (Φ b _), Units.smul_def, Units.smul_def, this, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [acts (jZ g i k l) (mz ..) (mz' ..) ?_ s0 le.2.2.2, ← mul_smul, (comm ..).eq, mul_smul]
    simp only [eq, steady_apply, seq_apply, ← map_mul, fn]
    exact congrArg _ (funext fun _ => SemiconjBy.units_inv_symm_left (a := o.map (emb _ Y.Fn).toMonoidHom) (conj _ (.inl ⟨(g, i, k, l), rfl⟩)))
  choose r dvd using dvd
  refine ⟨fun p => Φ b ((ζ p.1).1 p.2), fun _ => bal.mem_vecs (mem b0 _), fun a => (kills (mem c0 (ξ' a))).imp fun _ => .imp_right fun k =>
    ⟨∑ i, ∑ l, r (g, i, a, l) • W'⁻¹.1 • Φ s (τ i l), ?_⟩⟩
  have one := acts (u := 0) (y := 1) (y' := 1) (by simpa only [map_one] using R.jets_one le_rfl) (Y.all.one (T.nonneg le_rfl)) (Y.all.one (T.nonneg le_rfl)) (by simp) v0
    ((add_zero v).trans_le le.1) (ξ j a)
  rw [one_smul, map_one] at one
  rw [← k, ← acts jW my my (central ..) c0 le.2.1, ← eξ, add_right_comm]
  refine one.symm.trans ((congrArg (Φ b) (congrFun sum a).symm).trans (((Φ b).map_add ..).trans (congrArg (· + _) ?_)))
  rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine (map_sum (Φ b) ..).trans (Finset.sum_congr rfl fun i _ => eq_add_of_sub_eq' (.trans (b := ∑ k, still T.free ((1 - π g i) a k).1 • Φ b ((ζ i).1 k)) ?_ ?_))
  · simp only [Matrix.sub_apply, AddSubgroupClass.coe_sub, map_sub, sub_smul, Finset.sum_sub_distrib]
    exact congrArg (· - _) (.symm ((Fintype.sum_eq_single a fun k n => by simp [n.symm]).trans (by simp)))
  simp only [val, Finset.smul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [← mul_smul e, ← dvd, Finset.sum_smul]; simp only [mul_smul]

end NearSectionPair.Trivial
end FormsAsCovers.Summit.Prime.Yoneda
