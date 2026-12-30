import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.PoleLengths
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift
import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.PoleRanks

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Topology
open Maass.Reduction.ValuationRanks.Valuations (HasValue)
open scoped ENNReal

variable {K : Lin} [Tensor K] {ι κ : Type} [Finite ι] [Finite κ] {θ : ℝ} {S A : Set Site} {E' E : K.Sub Unit} {c : Cancel S E' E}

theorem rk_map_point_down {N : Lin} [Sited N] (x : Galois.Point K N) (t : (x c.ψ.graph).map .fst = ⊤)
    (d : Disjoint (x c.ψ.graph) (x ((E'.pow _).comap .snd)))
    (free : ∀ {ι : Type} [Finite ι] {V : N.Sub ι}, On c.newᶜ V → rk (V ⊓ (x c.Q).pow ι) = rk V * rk c.Q)
    {X : K.Sub ι} (o : On c.newᶜ X) (lo : E'.pow ι ≤ X) (hi : X ≤ E.pow ι) (f : Mat ι κ) :
    rk ((x (c.down X)).map f) = exc ((x X).map f) ((x E').pow κ) / (rk E - rk E') := by
  obtain ⟨b, e⟩ := exists_graph_of_rk t (by rw [x.rk_eq, Lin.Map.rk_graph])
  have inj {y : N.M} (h : ∀ a, (fun _ => b (fun _ => y) a) ∈ x E') : y = 0 := by
    rw [← e, x.map_comap_snd, Lax.map_pow] at d
    simpa using congrFun (mem_bot.1 (d.le_bot (x := Sum.elim (fun _ => y) (b fun _ => y)) ⟨Lin.Map.mem_graph.2 rfl, by simpa using h⟩)) (.inl ())
  let B : N.Map ι (ι × Fin c.n) := (b.right ι).comp (.ofMat (.pull Prod.fst))
  have val : x (c.along ι).graph = B.graph := (HasValue.pi (x := x.toSpec) fun _ => e.symm).comp (.ofMat _)
  have oE := x.on (c.off_new c.on_top); have oE' := x.on (c.off_new c.on_bot)
  set Z := (x E').pow (ι × Fin c.n)
  have layer {V} (o : On c.newᶜ V) (l : Z ≤ V) : rk (Z ⊔ V ⊓ (x c.Q).pow _) = rk Z + (rk V - rk Z) * rk c.Q := by
    have := rk_sup_add_inf Z (V ⊓ (x c.Q).pow _)
    rw [← inf_assoc, inf_eq_left.2 l, free o, free (Class.pow _ oE')] at this; linarith
  set P := Z ⊔ (x E).pow _ ⊓ (x c.Q).pow _
  have rP : rk P = rk Z + Nat.card ι := by
    rw [layer (Class.pow _ oE) (pow_mono (x.mono c.le))]; simp [Z]; linear_combination Nat.card ι * c.scale
  have eP : x ((c.along ι).range ⊔ E'.pow _) = P := by
    refine x.eq_of_ge ?_ ((rk_sup_le ..).trans ?_)
    · have : x (E ⊓ c.Q) = x E ⊓ x c.Q := x.map_inf_of_rk (by
        rw [(On.indep c.on_top c.on_Q c.disjoint).rk_inf]; simpa using (free oE).le)
      rw [c.range_along, Lax.map_pow]
      exact sup_le (pow_mono (x.mono le_sup_left)) fun v m => mem_pow.2 fun i => x.mono le_sup_right (this ▸ ⟨mem_pow.1 m.1 i, mem_pow.1 m.2 i⟩)
    · rw [rP, add_comm]; simpa [Z] using (c.along ι).rk_image_le ⊤
  have range : B.range ⊔ Z = P := by
    refine eq_of_le_of_rk_le (sup_le (by simpa [eP] using (x.image_le val ⊤).trans (x.mono (le_sup_left (b := E'.pow _)))) le_sup_left) ?_
    have := B.rk_preimage Z
    rw [show B.preimage Z = ⊥ from bot_unique fun y m => mem_bot.2 (funext fun i => inj fun a => by simp [B, Z] at m; exact m i a), exc] at this
    simp only [rk_bot] at this; linarith
  have key {V : N.Sub ι} (o : On c.newᶜ V) (lo : (x E').pow ι ≤ V) (hi : V ≤ (x E).pow ι) :
      rk (B.preimage (V.left _)) = (rk V - Nat.card ι * rk E') / (rk E - rk E') := by
    have l : Z ≤ V.left (Fin c.n) := fun v m => mem_left.2 fun k => lo (mem_pow.2 fun i => mem_pow.1 m _)
    have l' : V.left (Fin c.n) ≤ (x E).pow _ := fun v m => mem_pow.2 fun p => mem_pow.1 (hi (mem_left.1 m p.2)) p.1
    have : exc B.range (V.left _) = exc P (V.left _) := by rw [← range, exc, exc, sup_assoc, sup_eq_right.2 l]
    rw [B.rk_preimage, this, excess_eq_rank_sub_rank_inf₂, rP, sup_inf_assoc_of_le _ l, inf_right_comm, inf_eq_right.2 l', layer (Class.left _ o) l, eq_div_iff c.pos.ne']
    simp [Z]; linear_combination (rk V - Nat.card ι * rk E') * c.scale
  have lo' : (x E').pow ι ≤ x X := by simpa using x.mono lo
  have hi' : x X ≤ (x E).pow ι := by simpa using x.mono hi
  have o' := x.on o
  have e₁ : x (c.down X) = B.preimage ((x X).left _) :=
    x.eq_of_le (by simpa [Cancel.down, lo] using x.preimage_le val (X.left _)) (by rw [key o' lo' hi', c.rk_down_of_le o lo hi, x.rk_eq])
  have e₂ : B.preimage ((x X).left _) ⊓ ker f = B.preimage ((x X ⊓ ((x E').pow κ).comap f).left _) := by
    ext y
    have nat a k : f.app (fun i => b (fun _ => y i) a) k = b (fun _ => f.app y k) a :=
      f.app_natural (.mk' (fun z => b (fun _ => z) a) fun u v => congrFun (map_add b (fun _ => u) fun _ => v) a) y k
    simp only [mem_inf, Lin.Map.mem_preimage, mem_left, forall_and]
    refine and_congr_right fun _ => ?_
    simp [B, nat, funext_iff]
    exact ⟨fun h a k => by simp [h], fun h k => inj fun a => h a k⟩
  have r := rk_exact f (x (c.down X))
  rw [e₁, e₂, key o' lo' hi', key (by in_class) (le_inf lo' (pow_le_comap _ f)) (inf_le_left.trans hi')] at r
  have k := rk_exact f (x X ⊓ ((x E').pow κ).comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at k
  rw [e₁, excess_eq_rank_sub_rank_inf₂]; linear_combination r + (k - rk_exact f (x X)) / (rk E - rk E')

variable [ValuedField K]

theorem fib_inf_sub_pow {Y : K.Mod ι} {Q : K.Sub Unit} (q : On S Q) (y : Lies Sᶜ Y) : fib (Y ⊓ (sub Q).pow ι) = fib Y ⊓ (red Q).pow ι := by
  obtain ⟨U, l, u, q⟩ := On.exists_countable q
  obtain ⟨T, l', t, y⟩ := Lies.exists_countable y
  obtain ⟨X, T', -, -, d, o, le, e⟩ := exists_lift_fresh t u y (Lies.fib y) le_rfl
  refine ((fib.inf_le ..).trans (by simp [fib_sub])).antisymm ?_
  rw [← e, ← red.map_inf_pow (On.indep o q (by grind))]
  exact red_le_fib (by rw [← lat_inf_sub, Lax.map_pow]; gcongr)

theorem rk_inf_redMod_pow {V : (K.Red θ).Sub ι} {Q : K.Sub Unit} (p : 0 < θ) (q : On S Q) (v : On Sᶜ V) : rk (V ⊓ (redMod θ Q).pow ι) = rk V * rk Q := by
  have l := (lies_raiseMod V).2 v
  rw [← fibMod_raiseMod V, ← fibMod_sub, ← Lax.map_pow, ← fibMod_inf (ball_le_raiseMod V), rk_fibMod _, rk_fibMod _, rkMod_eq_integral _, rkMod_eq_integral _,
    ← intervalIntegral.integral_mul_const]
  generalize raiseMod V = Y at l
  congr 1; ext t
  rw [lead, Hom.map_inf, Lax.map_pow, twist_sub, fib_inf_sub_pow q (by sites), ← lead, rk_inf_pow (On.indep_compl (red.on q) (Lies.lead l _)).symm, red.rk_eq]

structure IntegralCancel (c : Cancel S E' E) : Prop where
  total : (red c.ψ.graph).map .fst = ⊤
  disjoint : Disjoint (red c.ψ.graph) (red ((E'.pow _).comap .snd))

theorem IntegralCancel.test_down (h : IntegralCancel c) {X : K.Sub ι} (o : On c.newᶜ X) (lo : E'.pow ι ≤ X) (hi : X ≤ E.pow ι) (f : Mat ι κ) (p : 0 < θ) :
    test θ f (c.down X) = exc ((redMod θ X).map f) ((redMod θ E').pow κ) / (rk E - rk E') := by
  rw [test_eq_rk _ _ p]
  refine rk_map_point_down _ (eq_of_le_of_rk_le le_top ?_) (disjoint_iff.2 (eq_of_le_of_rk_le bot_le ?_).symm) (rk_inf_redMod_pow p c.on_Q) o lo hi f
  · simpa [h.total, test_eq_rk _ _ p] using rk_map_red_le_test .fst c.ψ.graph p
  · have := red_le_excMod c.ψ.graph ((E'.pow _).comap .snd) p
    rw [excMod_eq_excess _ _ p, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, h.disjoint.eq_bot, red.rk_eq, (redMod θ).rk_eq, rk_bot] at this
    rw [rk_bot]; linarith

theorem IntegralCancel.lossLen_down (h : IntegralCancel c) {X : K.Sub (ι ⊕ κ)} (o : On c.newᶜ X) (lo : E'.pow _ ≤ X) (hi : X ≤ E.pow _) :
    .ofReal (rk E - rk E') * lossLen .fst (c.down X) = lossLen .fst X := by
  have le {L : Lin} {Q : L.Sub Unit} {X : L.Sub (ι ⊕ κ)} (l : Q.pow _ ≤ X) : Q.pow ι ≤ X.map .fst :=
    fun v m => ⟨Sum.elim v 0, l (by simpa using m), by simp⟩
  simp only [lossLen, ENNReal.mul_iSup]
  refine biSup_congr fun θ p => ?_
  rw [← ENNReal.ofReal_mul c.pos.le, h.test_down o lo hi _ p, ← c.down_map o hi,
    c.rk_down_of_le (Class.map _ o) (le lo) (map_le_iff.2 (hi.trans (pow_le_comap ..))),
    excess_of_ge₂ (le (by simpa using (redMod θ).mono lo)), test_eq_rk _ _ p, rk_pow, (redMod θ).rk_eq]
  have := c.pos; congr 1; field_simp; ring

theorem exists_integralCancel_in (l : E' < E) (cS : S.Countable) (o' : On S E') (o : On S E)
    (room : ∀ U : Set Site, U.Countable → Disjoint S U → ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ g '' U ⊆ A) :
    ∃ c : Cancel S E' E, IntegralCancel c ∧ c.new ⊆ A := by
  suffices ∃ c : Cancel S E' E, IntegralCancel c by
    obtain ⟨c, h⟩ := this
    obtain ⟨g, f, d⟩ := room _ c.countable c.disjoint
    let c' := c.copy g (Site.image_of_fix f) (On.fixed o' f) (On.fixed o f)
    have e : c'.ψ.graph = perm g c.ψ.graph := (Hom.map_graph (perm g).toHom).symm
    refine ⟨c', ⟨?_, ?_⟩, d⟩ <;> rw [e]
    · exact (by rw [red.map_perm, ← Hom.map_map, h.total, Lax.map_top] : (red (perm g c.ψ.graph)).map .fst = ⊤)
    · have := congr(perm g $h.disjoint.eq_bot)
      rw [Hom.map_inf, ← red.map_perm, ← red.map_perm, Hom.map_comap, Lax.map_pow, On.fixed o' f, Lax.map_bot] at this
      exact disjoint_iff.2 this
  obtain ⟨c, -⟩ := exists_cancel (lt_of_le_not_ge (red.mono l.le) fun k => l.ne (eq_of_le_of_red_le' l.le k)) cS (red.on o') (red.on o) cS
  obtain ⟨Q, oQ, eQ⟩ : ∃ Q, On Sᶜ Q ∧ red Q = c.Q := by
    obtain ⟨Q, e⟩ := red_surjective c.Q
    obtain ⟨U, u, d, q⟩ := exists_on_union c.new Q
    obtain ⟨g, f, d⟩ := exists_copy c.countable u cS d
    exact ⟨perm g Q, On.compl (On.copy q f) (c.disjoint.union_right d), by rw [red.map_perm, e, On.fixed c.on_Q f]⟩
  have eP : red (E' ⊔ E ⊓ Q) = red E' ⊔ red E ⊓ c.Q := by
    simpa [inf_comm, eQ] using red.map_layer_pow (On.indep_compl o oQ).symm (On.indep_compl o' oQ).symm l.le
  obtain ⟨G, le, e⟩ := exists_red_le (F := c.ψ.graph) (B := ((E' ⊔ E ⊓ Q).pow _).comap .snd) (by
    rw [red.map_comap_snd, Lax.map_pow, eP, ← c.range]
    exact fun v m => mem_comap.2 (le_sup_left (a := c.ψ.range) (by simpa using ⟨_, Lin.Map.mem_graph.1 m⟩)))
  have t : (red G).map .fst = ⊤ := by simp [e]
  obtain ⟨ψ, rfl⟩ := exists_graph_of_poleLen (X := G) (by simp [poleLen_eq_zero.2 t]) (by rw [← red.rk_eq, e, Lin.Map.rk_graph])
  have inj : ψ.preimage (E'.pow _) = ⊥ := red_eq_bot.1 (bot_unique ((red.preimage_le e _).trans (by rw [Lax.map_pow, c.injective])))
  obtain ⟨U, u, d, q⟩ := exists_on_union S ψ.graph
  obtain ⟨T, s, t', oT⟩ := On.exists_countable oQ
  refine ⟨⟨c.n, ψ, Q, U ∪ T, u.union t', d.union_right (disjoint_compl_right.mono_right s), l.le, o', o, On.inr oT, On.mono q (by grind), inj, ?_⟩, t, ?_⟩
  · refine eq_of_le_of_red_le' (sup_le (fun y m => ?_) (pow_mono le_sup_left)) ?_
    · obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m
      simpa only [mem_comap, Mat.pull_app, Sum.elim_inr] using le (x := Sum.elim x (ψ x)) (Lin.Map.mem_graph.2 rfl)
    · refine le_trans ?_ (red.sup_le ψ.range (E'.pow _))
      simp only [Lax.map_pow, eP]
      exact c.range.ge.trans (sup_le_sup_right (by simpa using red.image_le e ⊤) _)
  · show Disjoint (red ψ.graph) (red ((E'.pow (Fin c.n)).comap .snd))
    simp only [e, red.map_comap_snd, Lax.map_pow, disjoint_iff_inf_le]
    rintro v ⟨m, n⟩
    replace m := Lin.Map.mem_graph.1 m
    have z := mem_bot.1 (c.injective.le (x := fun i => v (.inl i)) (by rw [Lin.Map.mem_preimage, m]; simpa using n))
    rw [z, map_zero] at m
    rw [mem_bot]; ext (i | k); exacts [congrFun z i, congrFun m.symm k]

theorem exists_integralCancel (l : E' < E) (cS : S.Countable) (o' : On S E') (o : On S E) (cA : A.Countable) :
    ∃ c : Cancel S E' E, IntegralCancel c ∧ c.new ⊆ Aᶜ :=
  exists_integralCancel_in l cS o' o fun _ u d => (exists_copy cS u cA d).imp fun _ h => ⟨h.1, h.2.subset_compl_left⟩

end RankTwoForms.ValuedField
