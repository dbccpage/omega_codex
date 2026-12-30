import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.LatticeSums
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.NearlyFixingExchange
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Uniform

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {F : Form 𝓛} {P U V : Set Site} {N Z : E.Sub Unit} {r s ρ δ ε : ℝ} {c : Cheap 𝓛}

def Form.Fixed (F : Form 𝓛) (δ : ℝ) (t : 𝓛.K.Sub Unit → 𝓛.K.Sub Unit) : Prop :=
  exc (t (𝓛.emb 0 F.N)) (𝓛.emb 0 F.N) ≤ δ ∧ ∀ u, ∀ w ∈ 𝓛.means, (w fun z => exc (t (F.B u z)) (F.B u z)) ≤ δ

theorem Form.Valid.exists_swap (f : F.Valid) (v : V.Countable) (p : 0 < δ) : ∃ (T : Set Site) (Θ : _) (σ : Equiv.Perm Site), T.Countable ∧
    Disjoint (F.sites ∪ V) T ∧ 𝓛.neutral Θ ∧ IsPacking Θ ∧ On (F.sites ∪ T) Θ ∧ σ ⁻¹' F.sites ⊆ T ∧ (∀ x ∉ F.sites ∪ T, σ x = x) ∧
      F.Fixed δ fun A => turn (𝓛.emb 0 Θ) (perm σ A) := by
  obtain ⟨σ, d, fix⟩ := Maass.Hall.exists_exchange f.countable v
  obtain ⟨_, ⟨Θ, n, rfl⟩, o, k, near⟩ := (𝓛.neutral_isRich.image (Fun.const E)).exists_swap_family (X := fun b : Bool => perm σ (bif b then F.A else Fun.const E F.N))
    (fun b => 𝓛.surface_field_le_neutral_image (SubField.perm_mem _ σ (by cases b; exacts [const_mem_field .., f.field]))) σ⁻¹ (R := V \ F.sites) (v.mono Set.sdiff_subset)
    (fun s m => Equiv.Perm.inv_eq_iff_eq.2 (fix s (by grind)).symm) p
  obtain ⟨T, t, o'⟩ := exists_on Θ
  simp only [show ∀ X : (Fun E).Sub Unit, perm σ⁻¹ (perm σ X) = X by simp] at near
  replace o : On (V \ F.sites)ᶜ Θ := by simpa using o
  refine ⟨σ ⁻¹' F.sites ∪ T \ (F.sites ∪ V), Θ, σ, (f.countable.preimage σ.injective).union (t.mono Set.sdiff_subset), by sites, n,
    SubField.isPacking_of_emb _ k, by sites, by simp, fun x m => fix x (by grind), (excess_le_dist₂ ..).trans ?_, fun u w m => ?_⟩
  · simpa only [← SitedFieldEmbedding.map_perm, ← map_turn, Emb.dist_eq, cond] using (near false).le
  · refine (w.mono fun _ => excess_le_dist₂ ..).trans (le_of_eq_of_le ?_ (near true).le)
    simp only [turn_eq_relImage, ← 𝓛.emb_neutral u n]
    exact ((Huge.generic_of_mem m u).mean_dist ((((f.values u).perm σ).relImage (.const Θ)).of_mem m) ((f.values u).of_mem m)).trans (Emb.dist_eq ..)

theorem exists_transversal {G} (n : 𝓛.neutral N) (g : 𝓛.neutral G) (l : G ≤ N) (hi : rk G ≤ exc N Z) (u : U.Countable) (v : V.Countable)
    (oN : On U N := by sites) (oG : On U G := by sites) (oZ : On U Z := by sites) : ∃ (Γ : _) (Q : Set Site), Q.Countable ∧ Disjoint (U ∪ V) Q ∧ 𝓛.neutral Γ ∧
      On (U ∪ Q) Γ ∧ Γ ≤ N ∧ Γ ⊓ Z = ⊥ ∧ rk Γ = rk G ∧ exc G Γ ≤ rk G - exc G Z := by
  obtain ⟨C, c, i, z, -, e⟩ := 𝓛.neutral_isRich.exists_compl_in (𝓛.const_compatibility Z) g
  obtain ⟨Γ, k, lo, i', r, h⟩ := 𝓛.neutral_isRich.exists_general_between (fun _ : Unit => 𝓛.const_compatibility Z) c n (i.trans l) (rk_mono i) (rk_mono l)
  have z : Γ ⊓ Z = ⊥ := (h ()).elim (fun h => le_bot_iff.1 (by order)) fun h => rk_eq_zero.1 <| (rk_nonneg _).antisymm' <| by
    linarith [excess_eq_rank_sub_rank_inf₂ Γ Z, show exc N Z ≤ exc Γ Z from sub_le_sub_right (rk_mono (by order)) _]
  obtain ⟨σ, Q, f, q, d, d', o⟩ := exists_perm_fresh u v Γ
  refine ⟨_, Q, q, d.union_left d', 𝓛.neutral.perm_mem σ k, o, On.fixed oN f ▸ (perm σ).mono i', by simpa [On.fixed oZ f] using congr(perm σ $z), by simpa, ?_⟩
  nth_rw 1 [← On.fixed oG f]
  grw [Emb.excess_hom_eq, ← lo, excess_of_ge₂ i, e]

theorem relImage_diag {L : Lin} (N I : L.Sub Unit) : (N.map (.pull fun _ : Unit ⊕ Unit => ())).relImage I = N ⊓ I := by
  ext x
  simp only [mem_relImage, Lin.Sub.Rel, Lin.Sub.mem_map]
  refine ⟨fun ⟨y, a, z, b, e⟩ => ?_, fun m => ⟨x, m.2, x, m.1, by ext (_ | _) <;> simp⟩⟩
  obtain rfl : z = x := funext fun _ => by simpa using congrFun e (.inr ())
  obtain rfl : z = y := funext fun _ => by simpa using congrFun e (.inl ())
  exact ⟨b, a⟩

theorem relImage_sup_inr {L : Lin} (R : L.Sub (Unit ⊕ Unit)) (Z I : L.Sub Unit) :
    ((R ⊔ Z.map .inr).comap (.prod 1 (.pull (·, ())) : Mat (Unit ⊕ Unit × Unit) _)).relImage I = (R.relImage I ⊔ Z).left Unit := by
  trans ((R ⊔ Z.map .inr).relImage I).left Unit
  · ext; simp [Lin.Sub.Rel, Unique.forall_iff]
  rw [relImage, relImage, inf_comm, inf_comm _ R, sup_comm, sup_inf_assoc_of_le _ (map_le_iff.2 fun x _ => by simpa using zero_mem I), Lin.Sub.map_sup, sup_comm]
  congr 2; ext; simp

variable (𝓛) in
def GeneralMod (U Q : Set Site) (N Z Γ : E.Sub Unit) (Θ : E.Sub (Unit ⊕ Unit)) (ε : ℝ) : Prop :=
  ∀ u (M Y I J : 𝓛.K.Mod Unit) θ W, Y ≤ M → I ≤ M → (sub (𝓛.emb u Θ)).relImage I ⊔ sub (𝓛.emb u Z) = J → 0 ≤ θ → twist θ M ≤ J →
    On W Θ → Lies (U ∪ Q ∪ W)ᶜ M → Lies (U ∪ Q)ᶜ Y → Lies (U ∪ Q)ᶜ I → hallLen U (neutralLat 𝓛 N) (rk Γ) Y J ≤ len (neutralLat 𝓛 Γ • Y) J + ε * θ * rk (span M)

theorem exists_generalMod' (n : 𝓛.neutral N) (lo : 0 ≤ r) (hi : r ≤ exc N Z) (u : U.Countable) (v : V.Countable) (e : 0 < ε) (oN : On U N) (oZ : On U Z) (Θ) :
    ∃ (Γ : _) (Q : Set Site), Q.Countable ∧ Disjoint (U ∪ V) Q ∧ 𝓛.neutral Γ ∧ On (U ∪ Q) Γ ∧ Γ ≤ N ∧ rk Γ ≤ exc Γ Z + ε ∧ rk Γ = r ∧ GeneralMod 𝓛 U Q N Z Γ Θ ε := by
  obtain ⟨G, Q, q, d, g, o, l, rfl, h⟩ := exists_hall_relative (K := 𝓛.K) 𝓛.neutral_isRich (fun _ _ X _ => 𝓛.const_compatibility X) n oN u v lo (hi.trans (excess_le_rk₂ ..)) e
    fun b : Bool => ((bif b then Θ else N.map (.pull fun _ => ())) ⊔ Z.map .inr).comap (.prod 1 (.pull (·, ())) : Mat (Unit ⊕ Unit × Unit) _)
  have key (u b) {Y I J : 𝓛.K.Mod Unit} {θ C} (j : (sub (𝓛.emb u (bif b then Θ else N.map (.pull fun _ => ())))).relImage I ⊔ sub (𝓛.emb u Z) = J) (p : 0 ≤ θ)
      (k : twist θ (neutralLat 𝓛 N • Y) ≤ J) (y : Y ≤ sub C) (i : I ≤ sub C) {W} (_ : On W Θ) (_ : On (U ∪ Q ∪ W)ᶜ C) (oY : Lies (U ∪ Q)ᶜ Y) (oI : Lies (U ∪ Q)ᶜ I) :
      hallLen U (neutralLat 𝓛 N) (rk G) Y J ≤ len (neutralLat 𝓛 G • Y) J + ε * θ * rk C := by
    have := h (𝓛.emb u) b (fun _ _ _ _ x y => by simpa [𝓛.emb_neutral u x, 𝓛.emb_neutral u y] using 𝓛.red_sup x y) Y I (J.left Unit) θ C oY oI ?_ p
      (by simpa [Hall.product_eq_left, lat_emb n] using left_mono (κ := Unit) k) (by sites) (by cases b <;> dsimp only [cond] <;> sites) (by simpa) (by simpa)
    · rwa [lat_inf_sub, inf_eq_right.2 ((𝓛.emb u).mono l), lat_emb n, lat_emb g,
        Hall.len_product_unit ((smul_le_left (lat_mono ((𝓛.emb 0).mono l))).trans_within ⟨θ, k⟩), Emb.rk_eq] at this
    simp only [← j, Hom.map_comap, Hom.map_sup, Hom.map_map]
    exact relImage_sup_inr ..
  have small : rk G ≤ exc G Z + ε := by
    have p : IsPencil U (neutralLat 𝓛 N) (ball 0) (twist 1 (neutralLat 𝓛 N) ⊔ sub (𝓛.emb 0 Z)) := { countable := u, within := ⟨1, by simp [twist_zero]⟩ }
    have a := key 0 false (Y := ball 0) (I := ball 1) (J := twist 1 (neutralLat 𝓛 N) ⊔ sub (𝓛.emb 0 Z)) (C := ⊤)
      (by simp only [cond, Hom.map_map, relImage_diag, twist_lat]) zero_le_one (by simp [twist_zero]) (by simp) (by simp) (exists_on Θ).choose_spec.2 (by sites) (by sites) (by sites)
    refine (p.le_hallLen fun Y i w y => ?_).trans (a.trans (add_le_add ?_ (by simp)))
    · have b := len_mul_target Y (ball 1) (neutralLat 𝓛 N) ⊥ (𝓛.emb 0 Z)
      have t := len_triangle (ball 0) Y (ball 1)
      simp only [ball_mul_eq, bot_sup_eq, Lax.map_bot, sup_bot_eq, len_ball_ball zero_le_one] at b t
      grw [← mul_eq_smul, mul_comm _ Y, b, span_lat, Emb.excess_hom_eq, ← hi, mul_comm _ (rk G), ← mul_add, ← t]
      exacts [by simp, len_nonneg ..]
    · have i : neutralLat 𝓛 G ≤ neutralLat 𝓛 N := lat_mono ((𝓛.emb 0).mono l)
      grw [← mul_eq_smul, mul_ball_eq, twist_zero, ← i, len_twist_sup_sub _ _ zero_le_one]; simp
  exact ⟨G, Q, q, d, g, o, l, small, rfl, fun u M Y I J θ W y x j p t w _ oY oI => key u true j p
    (((twist θ).mono ((smul_le_self (I := neutralLat 𝓛 N) inf_le_right).trans y)).trans t) (y.trans (le_sub_span M)) (x.trans (le_sub_span M)) w (by sites) oY oI⟩

theorem exists_generalMod (n : 𝓛.neutral N) (lo : 0 ≤ r) (hi : r ≤ exc N Z) (u : U.Countable) (v : V.Countable) (e : 0 < ε) (oN : On U N) (oZ : On U Z) (Θ) :
    ∃ (Γ : _) (Q : Set Site), Q.Countable ∧ Disjoint (U ∪ V) Q ∧ 𝓛.neutral Γ ∧ On (U ∪ Q) Γ ∧ Γ ≤ N ∧ Γ ⊓ Z = ⊥ ∧ rk Γ = r ∧ GeneralMod 𝓛 U Q N Z Γ Θ ε := by
  obtain ⟨G, Q, q, d, g, o, l, small, rfl, key⟩ := exists_generalMod' n lo hi u v (half_pos e) oN oZ Θ
  obtain ⟨Γ, Q', q', d', k, o', i, z, r, near⟩ := exists_transversal n g l hi (u.union q) v
  refine ⟨Γ, Q ∪ Q', q.union q', by sites, k, by sites, i, z, r, fun u M Y I J θ W y x j p t w _ _ _ => ?_⟩
  have kills {X} (o : On (U ∪ (Q ∪ Q')) X) : twist θ (neutralLat 𝓛 X • Y) ≤ J := ((twist θ).mono ((smul_le_self inf_le_right).trans y)).trans t
  have a := len_sup_inf_sub (A' := span M ⊓ 𝓛.emb 0 G) p (kills (X := G) (by sites))
    (by rw [lat_smul, pow_unit, Hom.map_inf]; gcongr; exact y.trans (le_sub_span M)) (𝓛.emb 0 Γ)
  have := rk_nonneg (span M)
  grw [excess_inf_left₂ (U := U ∪ (Q ∪ Q')) _ _ _, Emb.excess_hom_eq, near, sub_le_iff_le_add'.2 small] at a
  grw [r, key u M Y I J θ W y x j p t w (by sites) (by sites) (by sites),
    len_eq_of_le_left (inf_le_left (b := sub (𝓛.emb 0 Γ))) J ⟨θ, kills (X := G) (by sites)⟩, a,
    len_mono_left (Y := neutralLat 𝓛 Γ • Y) (by rw [lat_smul, lat_smul, pow_unit, pow_unit]; order) J ⟨θ, kills (by sites)⟩]
  linarith

def HallUpTo {K : Lin} [Tensor K] [ValuedField K] (τ : K.Mod Unit → K.Mod Unit) (δ : ℝ) (S P : Set Site) (X Γ : K.Mod Unit) : Prop :=
  ∀ ⦃M Y J : K.Mod Unit⦄ ⦃θ⦄, M ≤ ball 0 → Y ≤ M → J ≤ M → 0 ≤ θ → twist θ M ≤ J → Lies (S ∪ P)ᶜ M → Lies (S ∪ P)ᶜ Y → Lies Pᶜ J →
    ∃ Y' ≤ Y, Lies (S ∪ P)ᶜ Y' ∧ Y ≲ Y' ∧ rk (span Γ) * len Y Y' + len (Y' * X) J ≤ len (Y * Γ) J + 2 * len (τ J) J + δ * θ * rk (span M)

theorem IsDown.hall {K : Lin} [Tensor K] [ValuedField K] {Z N Γ : K.Sub Unit} {T R W d} {M Y I J : K.Mod Unit} (D : IsDown Z T R d) (u : U.Countable) (y : Y ≤ M)
    (i : I ≤ M) (j : J ≤ M) (w : M ≲ J) (w' : M ≲ I) (comm : len J I = len I J)
    (hall : hallLen U (lat N) (rk Γ) Y (I ⊔ sub Z) ≤ len (lat Γ • Y) (I ⊔ sub Z) + (1 - rk Z) * ε) (oY : Lies Wᶜ Y)
    (_ : On U N) (_ : On (W \ R) Γ) (_ : T ⊆ U) (_ : U ⊆ W \ R) (_ : R ⊆ W) (_ : Lies (T ∪ R)ᶜ I) (_ : Lies (U \ T ∪ Wᶜ) J) : ∃ Y' ≤ Y, Lies Wᶜ Y' ∧ Y ≲ Y' ∧
      rk Γ / (1 - rk Z) * len Y Y' + len (Y' * d (lat N)) J ≤ len (Y * d (lat Γ)) J + 2 * len I J + ε := by
  have q := D.pos; have := D.on_sites
  have iN : lat N • Y ≤ M := (smul_le_self inf_le_right).trans y
  have iΓ : lat Γ • Y ≤ M := (smul_le_self inf_le_right).trans y
  have pencil : IsPencil U (lat N) Y (J ⊔ sub Z) := { countable := u, within := by within }
  obtain ⟨Y', min⟩ := pencil.exists_isHallMin (rk Γ) (rk_nonneg _)
  have oY' := min.lies oY (by sites)
  have iY := (pencil.smul_le min.le).trans iN
  refine ⟨Y', min.le, oY', min.within, ?_⟩
  have a := pencil.hallLen_le_add_kernel (rk Γ) (J' := I ⊔ sub Z) (by within) (rk_nonneg _)
  have b := len_triangle (lat Γ • Y) (J ⊔ sub Z) (I ⊔ sub Z)
  have e₁ := D.len_off I J; have e₂ := D.len_off J I
  rw [D.off _, eq_div_iff q.ne'] at e₁ e₂
  grw [len_mono_left inf_le_right _, len_sup_of_le le_sup_right, ← min.eq] at a
  rw [len_sup_of_le le_sup_right, ← e₂, comm] at b
  simp only [← mul_eq_smul, mul_comm (lat _)] at a b hall iY iΓ
  rw [← D.mul Y' _, ← D.mul Y _, D.len_off _ J, D.len_off _ J]
  field_simp
  linarith

theorem Cheap.Fits.exists_hall (h : c.Fits F P s) (f : F.Valid) (v : V.Countable) (p : 0 < δ) (r : 0 ≤ ρ) : ∃ (T : Set Site) (Γ τ t : _), T.Countable ∧
    Disjoint (V ∪ (F.sites ∪ P)) T ∧ Fits { c with N := Γ } F (P ∪ T) s ∧ Γ ≤ c.N ∧ Γ ⊓ c.Z = ⊥ ∧ IsSwap (F.sites ∪ T) τ t ∧ F.Fixed δ t ∧ ∀ u,
      rk (span (c.d u (neutralLat 𝓛 Γ))) = min ρ (rk (span (c.at u))) ∧ HallUpTo τ δ F.sites (P ∪ T) (c.at u) (c.d u (neutralLat 𝓛 Γ)) := by
  obtain ⟨T, Θ, σ, t, d, n, k, o, pre, fix, near⟩ := f.exists_swap (v.union h.countable) p
  have := h.facts; have q := h.scalar.pos; have U : (F.sites ∪ P \ c.R).Countable := f.countable.union (h.countable.mono Set.sdiff_subset)
  obtain ⟨Γ, Q, cQ, d', g, oΓ, l, z, rΓ, hall⟩ := exists_generalMod (Z := c.Z) (r := min (ρ * (1 - rk c.Z)) _) h.neutral (le_min (by positivity) (exc_nonneg ..))
    (min_le_right ..) U (v.union (h.countable.union t)) (mul_pos q p) h.on_sites (by sites) Θ
  have swap := isSwap_turn (U := F.sites ∪ (T ∪ Q)) (σ := σ) (k.hom (𝓛.emb 0).toHom)
    (Hall.Neutral.unimodular (fun _ _ _ _ x y => by simpa using 𝓛.red_sup x y) n) (by sites) fun x m => fix x (by grind)
  refine ⟨T ∪ Q, Γ, _, _, t.union cQ, by sites, ⟨h.countable.union (t.union cQ), by sites, g, l.trans h.le, by sites, by sites, h.scalar, h.down⟩,
    l, z, swap, near, fun u => ?_⟩
  have D := h.down u
  have rank : rk (span (c.d u (neutralLat 𝓛 Γ))) = rk Γ / (1 - rk c.Z) := by
    rw [D.rk_eq (neutralLat 𝓛 Γ) inf_le_right, ← lat_emb g u, span_lat, Emb.excess_hom_eq, excess_eq_rank_sub_rank_inf₂, z]; simp [rk_bot]
  refine ⟨by rw [rank, Cheap.at, D.rk_eq (neutralLat 𝓛 c.N) inf_le_right, ← lat_emb h.neutral u, rΓ, ← min_div_div_right q.le]; simp [q.ne'], fun M Y J θ m y i p kills oM oY oJ => ?_⟩
  have moved : Lies (F.sites ∪ P ∪ Q)ᶜ (move σ J) := lies_move.2 (Lies.mono oJ fun a => by
    have x := fun h => σ.injective (fix (σ a) h); have y := @pre a; have z := h.disjoint; clear * - x y z d d'; grind)
  have kills' := (swap.off (twist θ M)).ge.trans (swap.mono kills); have oI := swap.lies oJ
  replace hall := hall u M Y (move σ J) _ θ _ y (((move σ).mono i).trans (Lies.fixed (S := (F.sites ∪ T)ᶜ) (by sites) fix).le)
    (by rw [← turn_eq_relImage, 𝓛.emb_neutral u n]) p (le_sup_of_le_left kills') o (by sites) (by sites) (Lies.mono moved (by sites))
  rw [rank, ← (𝓛.emb 0).rk_eq Γ, ← (𝓛.emb u).rk_eq c.Z]
  exact D.hall U y ((swap.mono i).trans (swap.off M).le) i ⟨θ, kills⟩ ⟨θ, kills'⟩ (swap.len_comm i ⟨θ, kills⟩) (by simpa only [Emb.rk_eq, mul_assoc] using hall) oY
    (by sites) (by sites) (by sites) (by sites) (by sites) (Lies.mono oI (by sites)) (by sites)

end RankTwoForms.Lift
