import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Compression
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Contact
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Lines
import Gln.GaussianModel.AllRanks.VarietyProperties.ModeratePlaces
namespace FormsAsCovers.Blur.Equation
open Curves Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology MeasureTheory Diagonal Skoda
open QuaternionForms hiding red ulim Profile
open Maass (Profile udiag)
open Grand.Variety (late Consts)
open scoped Matrix

theorem norm_mul_le_add_exc_ran {F R : Type} [OpField F] [OpField R] (φ : F →ₒ R) (q : R) (e b : F) : ‖q * φ e‖ ≤ ‖q * φ b‖ + exc (ran e) (ran b) := by
  obtain ⟨c, reg⟩ := OpField.regular b
  have sum := rk_sup_add_inf (ran (e - b * (c * e))) (ran b)
  have zero : ran (e - b * (c * e)) ⊓ ran b = ⊥ := bot_unique fun x m => by
    obtain ⟨⟨y, one⟩, z, two⟩ := (Lin.Sub.mem_inf.1 m).imp mem_ran.1 mem_ran.1
    have k : b * c * x () = x () := by rw [two, ← mul_assoc, reg]
    exact Lin.Sub.mem_bot.2 (funext fun _ => k.symm.trans (by simp [one, ← mul_assoc, mul_sub, reg]))
  have le : ran (e - b * (c * e)) ≤ ran e ⊔ ran b := by rw [sub_eq_add_neg, ← mul_neg]; exact ran_add_le le_sup_left ((ran_mul_le ..).trans le_sup_right)
  rw [zero, rk_bot, rk_ran (e - _)] at sum
  grw [show q * φ e = q * φ b * φ (c * e) + q * φ (e - b * (c * e)) by simp [mul_sub, mul_assoc], norm_add_le, rank_mul_le_left, rank_mul_le_right q (φ (e - _)), OpHom.rank_map, exc]
  linarith [rk_mono (sup_le le le_sup_right)]

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {𝓖 : Setting L n} {K : Type} [OpField K] [Consts K S.F]
  {W t δ θ r : ℝ} {j : S.F₁ →ₒ S.F} {s : S.R₁}

theorem deg_fst (m : s ∈ S.sec₁ t) : Deg S (t, 0) (S.fst (S.Θ (-t) * s)) := by
  simpa [Deg, Square.theta, -map_mul, ← map_mul S.fst, ← mul_assoc, ← AddChar.map_add_eq_mul] using m.1

theorem deg_snd (m : s ∈ S.sec₁ t) : Deg S (0, t) (S.snd (S.Θ (-t) * s)) := by
  simpa [Deg, Square.theta, -map_mul, ← map_mul S.snd, ← mul_assoc, ← AddChar.map_add_eq_mul] using m.2

theorem deg_factor (side : j ∈ [S.y, S.x]) (p : 0 ≤ t) (m : s ∈ S.sec₁ t) : Deg S (t, t) (UltraPower.map late j (S.Θ (-t) * s)) := by
  obtain rfl | rfl := List.mem_pair.1 side
  exacts [(deg_fst m).mono ⟨le_rfl, p⟩, (deg_snd m).mono ⟨p, le_rfl⟩]

def IsChainAt (P : Places S 𝓖) (j : S.F₁ →ₒ S.F) (c : P.Index → Chain n) : Prop := ∀ σ (u : ℕ → Op _), (∀ i, Place.mapOf (u i) = (𝓖.u σ i).rep.1) →
  ∀ᵐ x ∂P.μ, (c x).val σ = QuaternionForms.mean (P.val x (.mk late fun i => j (S.fixed (u i))))

theorem Chart.kills_about (C : Chart S W t δ) (a) {e : S.F₁} (l : ran e = S.emb (C.T.K (C.α.about a))) :
    ‖C.p (C.cell a) * UltraPower.diag late e‖ ≤ 2 * δ * (C.α.mass / W) := by
  obtain ⟨b, k⟩ := ran_surjective (S.emb (C.T.K ((C.ψ (C.cell a)).about 0)))
  have := C.full.pos
  grw [norm_mul_le_add_exc_ran _ _ e b, C.kills _ b k.le, l, k, Emb.excess_hom_eq, C.T.excess_kernel_le,
    show (C.ψ (C.cell a)).about 0 - C.α.about a = Maass.Divisor.about (C.ψ (C.cell a) - C.α.about (shift a)) (0 : V n) by ext; simp [shift_inv, shift_mul, neg_add_eq_sub, ← sub_eq_add_neg],
    Maass.Divisor.mass_about, C.full.unit, C.near]
  apply le_of_eq; ring

theorem exists_jets (h : Facts S 𝓖 K) (P : Places S 𝓖) (side : j ∈ [S.y, S.x]) : ∃ c, IsChainAt P j c ∧ ∀ {W t δ}, 0 ≤ t → ∀ C : Chart S W t δ, ∀ᵐ x ∂P.μ,
    ∃ J : Jets (P.Field x) C.α W, IsChainOf J.line (c x) ∧ J.N = ⊤ ∧ J.frame.sites = C.T.sites ∧ J.unit = C.α.mass / W ∧
      ∀ a e, ran e ≤ J.K a → ‖valueAt P x j t (C.p (C.cell a)) * e‖ ≤ 2 * δ * J.unit := by
  obtain ⟨p, mod, val⟩ := P.marginal _ (h.isFactor j side)
  obtain ⟨c, order, frames, ranges⟩ := mod.elim (fun {X} _ μ place => ∃ c : X → Chain n,
      (∀ σ, ∀ᵐ x ∂μ, (c x).val σ = QuaternionForms.mean ((place x).val (ultralimitAuto _ fun i => (𝓖.u σ i).rep))) ∧
      (∀ W T, Value.Full (Sht.line (matrices L) n) W T → ∀ᵐ x ∂μ, ∃ U, IsFrameAt (c x) T U ∧ ∀ ψ, U.K ψ = (place x).point (udiag _ _ (T.K (ψ.about 0)))) ∧
      ∀ e : Op _, ∀ᵐ x ∂μ, (place x).point (udiag _ _ e.range) = ran ((place x).val (Maass.ultralimitMap late fun _ => Place.mapOf e))) fun Q => by
    choose s m e using fun j => (FarHeightComposite.forall_heights (P := fun h => ∃ s ∈ 𝓖.sights, h = s.height)).2 (fun s m => ⟨s, m, rfl⟩) _ ((FarHeightComposite.heights 𝓖.sights).equivFin.symm j).2
    obtain ⟨c, order, frames⟩ := exists_chains (funext e) Q fun b σ => ((𝓖.tracks σ).gap (m b)).mono_left Nat.hyperfilter_le_atTop
    refine ⟨c, order, frames, fun e => ?_⟩
    have graph : udiag late _ e.graph = (Maass.ultralimitMap late fun _ => Place.mapOf e).graph := by rw [← Maass.ultralimit_graph, Place.graph_mapOf]; rfl
    have b : bounded (Place.listed (FarHeightComposite.heights 𝓖.sights)) late (udiag late _ e.graph) := bounded_udiag trivial
    filter_upwards [Q.ae_map .snd b, Q.ae_finite (graph ▸ b)] with x map f
    rw [Op.range, Hom.map_map, map, graph, f.eq, ← range_toOp]; rfl
  refine ⟨c, fun σ u e => (order σ).mono fun x k => k.trans (congrArg _ ?_), fun {W t δ} pt C => ?_⟩
  · refine .trans (by simp only [e]; rfl) ((val u ?_).2 x)
    simpa only [IsTight, ← Place.graph_mapOf, e, Maass.ultralimit_graph] using! IsBoundedSelfAgreeing.bounded (a := fun i => (𝓖.u σ i).rep) (by simpa using 𝓖.scalarlike σ)
  have cell (i) : ∀ᵐ x ∂P.μ, ∃ b, p x (udiag _ _ (C.T.K ((C.ψ i).about 0))) = ran b ∧ ‖valueAt P x j t (C.p i) * b‖ ≤ δ * (C.α.mass / W) := by
    obtain ⟨e, range⟩ : ∃ e : Op _, e.range = C.T.K ((C.ψ i).about 0) := have ⟨_, c⟩ := exists_isCompl (C.T.K ((C.ψ i).about 0)); (Op.exists_proj c).imp fun _ h => h.2.1
    obtain ⟨f, same⟩ := val (fun _ => e) (bounded_udiag trivial)
    have g := (deg_factor side pt (C.mem i)).isFunction
    obtain ⟨R, hR⟩ := h.exists_functions
    filter_upwards [ranges e, P.mul g f, P.rank_le ((hR _).1 (mul_mem ((hR _).2 g) ((hR _).2 f)))] with x r m l
    refine ⟨_, range ▸ r, ?_⟩
    grw [same, valueAt, ← m, l, ← C.kills i (S.fixed e) (by rw [← range, ← range_toOp]; simp [Pair.fixed, Op.range]), ← rank_mul_le_right (S.Θ (-t)) (C.p i * _), ← mul_assoc,
      ← (UltraPower.map late j).rank_map (_ * _), map_mul _ (_ * _)]
    exact le_of_eq (congrArg (‖_ * ·‖) (by rw [UltraPower.map_diag]; rfl))
  filter_upwards [frames W _ C.full, ae_all_iff.2 cell] with x ⟨U, ⟨⟨A, _, chain, mem⟩, width, unit, sites⟩, ker⟩ cell
  rw [C.full.unit] at unit
  have := C.full.pos
  refine ⟨⟨A, U, mem, width.trans C.full.width, C.pos, C.wide⟩, chain, by simp [Curves.Jets.N, ker, C.full.top], sites, by simp [Curves.Jets.unit, unit, div_eq_inv_mul], fun a e l => ?_⟩
  obtain ⟨b, range, small⟩ := cell (C.cell a)
  have k := U.excess_kernel_le (C.α.about (shift a)) (C.ψ (C.cell a))
  grw [ker (C.ψ _), unit, C.near] at k
  refine (norm_mul_le_add_exc_ran (.id _) _ e b).trans ((add_le_add small (le_trans (by rw [← range]; gcongr; exact l) k)).trans_eq ?_)
  simp only [Curves.Jets.unit, unit]; ring

noncomputable def Chart.pair (C C' : Chart S W t δ) (i : C.ι × C'.ι) : S.R := S.fst (S.Θ (-t) * C.p i.1) * S.snd (S.Θ (-t) * C'.p i.2)

theorem Chart.deg_pair (C C' : Chart S W t δ) (i) : Deg S (t, t) (C.pair C' i) := by
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using! (deg_fst (C.mem i.1)).mul (deg_snd (C'.mem i.2))

variable (S) in
theorem exists_nearly {U} (full : Value.Full (Sht.line (matrices L) n) W U) (α ψ : Profile (FarGroup n)) (I : Type) [Fintype I] (lt : 2 * ψ.mass / W < r) :
    ∃ θ > 0, ∀ {t δ}, 2 * δ ≤ 1 → ∀ C C' : Chart S W t δ, Disjoint (U.sites ∪ C.sites) C'.sites → ∀ (A : Set (Label n)) (u u' : I → V n),
    (∀ h ∈ A, ∃ w, ∀ i s s', 0 < α (shift s) → 0 < α (shift s') → α (shift s) + α (shift s') ≤ ψ (shift (h.1⁻¹.1 *ᵥ (u i + s) - (u' i + s') - w))) →
    ∀ {k : ℕ} (f : Fin k → C.ι × C'.ι), (∀ l, ∃ i a b, C.α.about a ≤ α.about (u i) ∧ C'.α.about b ≤ α.about (u' i) ∧ (C.cell a, C'.cell b) = f l) →
    ∀ c : Fin k → S.R, (∀ l, c l ∈ S.poly) → S.Nearly A θ (2 * r + k * (3 * (2 * δ) * (C.α.mass / W * (C'.α.mass / W)))) (∑ l, c l * C.pair C' (f l)) := by
  have := Classical.decEq I
  obtain ⟨θ, pθ, main⟩ := exists_depth full α ψ I (sub_pos.2 lt)
  have : Fact (0 < θ) := ⟨pθ⟩
  refine ⟨2⁻¹ * θ, by positivity, fun {t δ} small C C' dis A u u' box k f pairs c poly => ?_⟩
  have map {R R' γ : Type} [OpField R] [OpField R'] [MulAction 𝔖 γ] (φ : R →ₒ R') {a} {z : γ} (o : a ⫫ z) : φ a ⫫ z := o.of fun g f => by rw [← map_smul, f]
  have this (l : Fin k) : ∃ i : I, ∃ e e' : S.F₁, e * e = e ∧ e' * e' = e' ∧ e ⫫ e' ∧ S.emb (C.T.K (α.about (u i))) ≤ ran e ∧ S.emb (C'.T.K (α.about (u' i))) ≤ ran e' ∧
      ‖C.pair C' (f l) - C.pair C' (f l) * UltraPower.diag late (S.y (1 - e) * S.x (1 - e'))‖ ≤ 3 * (2 * δ) * (C.α.mass / W * (C'.α.mass / W)) := by
    obtain ⟨i, a, b, la, lb, eq⟩ := pairs l
    have lies (C : Chart S W t δ) (a : V n) := lies_prod.2 ⟨(C.lies (C.cell a)).of (y := S.Θ (-t) * C.p (C.cell a)) fun g f => by rw [smul_mul', f, S.Θ_scalar],
      (on_iff_lies.1 (S.emb.on (C.T.on_K (C.α.about a)))).mono C.subset⟩
    obtain ⟨⟨qq, _⟩, _, _⟩ := by simpa only [prod_apart, apart_prod] using (lies C a).apart (lies C' b) (Set.disjoint_union_left.1 dis).2
    obtain ⟨e, ⟨idem, range⟩, o⟩ := exists_idem_apart (X := S.emb (C.T.K (C.α.about a))) (z := (S.Θ (-t) * C'.p (C'.cell b), S.emb (C'.T.K (C'.α.about b)))) (apart_prod.2 ⟨‹_›, ‹_›⟩)
    rw [apart_prod] at o
    obtain ⟨e', ⟨idem', range'⟩, o'⟩ := exists_idem_apart (z := (S.Θ (-t) * C.p (C.cell a), e)) (Apart.prod ‹_› o.2).symm
    rw [apart_prod] at o'
    have side (C : Chart S W t δ) (a) (j : S.F₁ →ₒ S.F) {e} (idem : e * e = e) (range : ran e = S.emb (C.T.K (C.α.about a))) :
        ‖UltraPower.map late j (S.Θ (-t) * C.p (C.cell a)) - UltraPower.map late j (S.Θ (-t) * C.p (C.cell a)) * UltraPower.map late j (UltraPower.diag late (1 - e))‖ ≤
          2 * δ * (C.α.mass / W) ∧ ‖UltraPower.map late j (UltraPower.diag late (1 - e))‖ ≤ C.α.mass / W := by
      have := C.full.pos; have := C.pos; have := C.wide
      constructor
      · grw [← map_mul, ← map_sub, OpHom.rank_map, map_sub, map_one, mul_one_sub, sub_sub_cancel, mul_assoc, rank_mul_le_right, C.kills_about a range]
      rw [OpHom.rank_map, OpHom.rank_map, rank_one_sub idem, ← rk_ran, range, Emb.rk_eq, C.T.rk_K_of_le (by simp [C.full.width]; linarith), C.full.unit, C.full.width,
        Maass.Divisor.mass_about]
      apply le_of_eq; field
    have both {a b : S.R₁} (o : a ⫫ b) : S.fst a ⫫ S.snd b := map _ (map _ o.symm).symm
    have pq := both (map (UltraPower.diag late) (one_apart.sub o.1))
    refine ⟨i, e, e', idem, idem', o'.2.symm, range ▸ S.emb.mono (C.T.K_anti la), range' ▸ S.emb.mono (C'.T.K_anti lb), le_of_eq_of_le ?_ (rank_tensor_sub ?_ small
      (side C a S.y idem range).1 (side C' b S.x idem' range').1 (side C a S.y idem range).2 (side C' b S.x idem' range').2)⟩
    · rw [pq.commute.mul_mul_mul_comm, ← eq, map_mul (UltraPower.diag late)]; simp only [UltraPower.map_diag]; rfl
    simp only [prod_apart, apart_prod]
    exact ⟨⟨both qq, pq⟩, both (map _ (one_apart.sub o'.1)).symm, both (map _ (one_apart.sub (map _ (one_apart.sub o'.2)).symm))⟩
  choose i e e' idem idem' o le le' near using this
  choose d mem eq using fun l => Pair.mem_poly.1 (mul_mem (poly l) (C.deg_pair C' (f l)).poly)
  rw [← add_sub_cancel (UltraPower.mk late (∑ l, d l * fun _ => S.y (1 - e l) * S.x (1 - e' l))) (∑ l, c l * _)]
  refine .add (Pair.nearly_mk.2 fun ε p => .of_forall fun m => .mono (θ := 2⁻¹ * θ) (ε := 2 * r) (fun E _ z h label contact => ?_) (by linarith) (by linarith)) (.of_norm ?_)
  swap
  · rw [map_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ fun l _ => le_trans ?_ (near l)).trans (by simp)
    rw [map_mul, eq, mul_assoc, ← mul_sub]; exact rank_mul_le_right ..
  obtain ⟨w, box⟩ := box h label
  have key := main (Y := z.comp S.y) h.2.1 h.2.2 contact.left contact.near C.full C'.full (dis.mono (Set.union_subset_union_right _ C.subset) C'.subset) u u' w box
    (fun x : I => ∑ l with i l = x, z (d l m) * (z (S.y (1 - e l)) * z (S.x (1 - e' l))))
    (fun _ => le_v_sum fun l _ => v_mul_nonneg (contact.integral (mem l m)) (v_mul_nonneg (contact.left _) (contact.right _))) fun x a sub => by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun l mem => ?_
      obtain rfl := (Finset.mem_filter.1 mem).2
      simp only [map_sub, map_one, mul_assoc (z (d l m))]
      refine mul_eq_zero_of_right _ <| ((projAlong_one_sub (contact.left _) (by simp only [← map_mul, idem])).mul (projAlong_one_sub (contact.right _) (by simp only [← map_mul, idem']))
        (one_apart.sub (map _ (map _ (one_apart.sub (map _ (map _ (o l).symm))).symm))).commute).ran_le.1 (sub.trans ?_)
      simpa using! sup_le_sup ((linEmb (z.comp S.y)).mono (le l)) ((linEmb (z.comp S.x)).mono (le' l))
  simp only [Finset.sum_filter] at key
  rw [Finset.sum_comm] at key
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at key
  replace key := (le_size _ (δ := 2⁻¹) (by norm_num) (by norm_num)).trans key
  simp only [Finset.sum_apply, Pi.mul_apply, map_sum, map_mul]; linarith

end FormsAsCovers.Blur.Equation
