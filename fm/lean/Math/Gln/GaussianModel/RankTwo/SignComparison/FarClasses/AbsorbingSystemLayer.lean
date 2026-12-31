import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.PresentationBasis

namespace RankTwoForms.Same.Side
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights Heights.Complete Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {θ Θ Λ : ℝ}

theorem exists_layers (γ : Weight P) (Γ : K.Sub Unit) (A : P → K.Sub Unit) (o : θ < Θ) (q : 0 ≤ Λ) :
    ∃ Ψ : K.Sub (Unit ⊕ Unit), ∀ δ ∈ Ioc 0 θ, letI Z := (redMod δ Ψ).relImage ⊥
      exc (redMod δ Γ) Z + Λ * (γ fun z => exc Z (redMod δ (A z))) ≤ γ.lenHull Λ (lat Γ) (vanish (lat Γ) A fun _ => Θ) / (Θ - θ) := by
  obtain ⟨Q, hi, w, cost⟩ : ∃ Q, γ.IsLenMinimiser Λ (lat Γ) (vanish (lat Γ) A fun _ => θ) Q := ⟨_, γ.isLenMinimiser ..⟩
  have b := lat_le_ball Γ
  obtain ⟨a, -, e⟩ := exists_act_lat (M := twist (-θ) Q ⊔ ball 0) (A := ⊤) core_eq_bot (by simp)
  refine ⟨a.graph, fun δ ⟨p, l⟩ => ?_⟩
  have t := sub_nonneg.2 l
  have eq : (redMod δ a.graph).relImage ⊥ = fibMod δ (twist (δ - θ) Q) := by
    have : a.act (ball δ) = twist (δ - θ) Q ⊔ ball δ := by rw [act_ball, ← lat_top, e]; simp [sub_eq_add_neg, add_comm]
    rw [← fibMod_sup_ball _ p, ← this, act_eq_relImage, relImage_bot, ← fibMod_sub, ← fibMod_sup_ball _ p, ← fibMod_comap _ le_sup_right p, ← relImage_bot,
      ← ball_prod, relImage_sup_prod]
    simp [fibMod_sup_ball _ p]
  have mid := twist_le (lat Γ) t
  have len₁ : len (lat Γ) (twist (δ - θ) Q ⊔ ball δ) ≤ len (twist (θ - δ) (lat Γ)) Q :=
    (len_mono_right _ le_sup_left).trans_eq (by rw [len_twist_right ..]; simp)
  have share₁ : (γ fun z => len (twist (δ - θ) Q ⊓ ball 0) (sub (A z) ⊔ ball δ)) ≤ γ.lenShare (vanish (lat Γ) A fun _ => θ) (Q ⊓ twist (θ - δ) (lat Γ)) := by
    refine le_of_eq_of_le (b := γ.lenShare (vanish (ball 0) A fun _ => θ) (Q ⊓ ball (θ - δ)))
      (γ.congr fun z => by rw [← len_twist (θ - δ) ..]; simp [vanish_ball, sup_comm]) (γ.lenShare_mono (fun z => sup_le_sup_right ((twist θ).mono b) _) ?_)
    exact le_inf inf_le_left (by simpa [lat] using inf_le_of_left_le (b := ball (θ - δ)) (hi.trans (lat_le_sub Γ)))
  rw [eq, ← fibMod_lat Γ]
  simp only [← fibMod_sub, excess_fibMod _ _ p, Weight.div_const, inf_of_le_left b]
  have first := γ.lenHull_le Λ (vanish (lat Γ) A fun _ => θ - δ) (sup_le mid hi)
  rw [sup_comm, γ.lenShare_sup_of_le fun _ => le_sup_left, sup_comm] at first
  have share := γ.lenShare_mono (B := vanish (lat Γ) A fun _ => θ - δ) (C := fun z => vanish (lat Γ) A (fun _ => θ) z ⊔ Q ⊓ twist (θ - δ) (lat Γ))
    (fun z => sup_le (vanish_le_vanish (sub_le_self _ p.le)) (inf_le_right.trans le_sup_left)) (le_refl Q)
  rw [γ.lenShare_quot inf_le_left _] at share
  have convex := (γ.convexOn_lenHull Λ (lat Γ) A).slope_mono_adjacent (z := Θ) t (mem_Ici.2 (by linarith)) (sub_lt_self _ p) o
  replace convex := (div_le_iff₀ (by linarith)).1 (convex.trans (div_le_div_of_nonneg_right (sub_le_self _ (γ.lenHull_nonneg ..)) (sub_pos.2 o).le))
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ p]
  linarith [len_eq_of_le_left mid Q, mul_le_mul_of_nonneg_left (add_le_add share share₁) q]

variable {𝓢 : Component.Surface K P} {X : Frame K P} {Y : K.Mod Unit} {M W : Space K P} {n : ℕ} {k v ε : ℝ}

theorem hullAt_le {T V Ψ Λs m} (h : Based 𝓢.g T V Ψ Λs m v θ ε X Y n M) (x : X.Valid) (y : Y ≤ X.lat) (p : 0 < θ) (pv : 0 < v) (e0 : 0 ≤ ε) {e} (small : ε ≤ e)
    (deep : X.share 𝓢.g (fun _ => k) Y ≤ e * θ) (lo : (1 - e) * θ * v ≤ X.hull 𝓢 (k + θ) v Y) (w : W.Valid) (d : Disjoint W.sites M.sites)
    (o : Off W.sites (X, Y)) (l : θ ≤ Θ) (q : 0 ≤ Λ) :
    (W.toSample₂ * M.toSample₂).hullAt 𝓢.g Θ (Λ * X.κ) ≤ (padHull 𝓢 W (k + Θ) Λ (X, Y) / Θ + 5 * e * Λ) * (X.κ * M.rank * W.rank) := by
  obtain ⟨s, os, ker, into, R, rn, shR, onto⟩ := h.presents
  have κ0 := x.κ_pos; have r0 := x.rank_pos; have ρ0 := h.rank_pos; have vκ := mul_pos pv κ0
  let N : Space K P := { M with sites := M.sites ∪ X.sites }
  have vN : N.Valid := ⟨h.countable.union x.countable, On.inl h.source_on, fun z => On.inl (h.kernel_on z), h.rank_eq, ρ0⟩
  have lN : N.lat = ball 0 := by simp [Space.lat, N, h.source]
  have top : Y.pow (Fin n) ≤ X.lat.pow _ := by gcongr
  have lift : n * 𝓢.g.lenShare (X.vanish fun _ => k) Y ≤ e * θ * M.rank := by rw [x.lenShare_eq, ← mul_assoc, ← h.rank, mul_comm]; gcongr
  have et : 0 ≤ e * θ := mul_nonneg (e0.trans small) p.le
  have maps : Maps 𝓢.g N X.toSpace s k θ (5 * e) := by
    have low : 𝓢.g.lenShare (pull X.toSpace s k) N.lat ≤ e * θ * M.rank := by
      rw [lN, lenShare_pull _ (into.trans top)]
      exact (𝓢.g.lenShare_le_lenShare _ into).trans (by simpa [lenShare_pow _ y] using lift)
    refine ⟨vN, x.1, subset_union_right, On.inl os, lN ▸ into.trans top, ker, p, by linarith [mul_nonneg et ρ0.le], ?_⟩
    suffices (1 - 4 * e) * θ * M.rank ≤ 𝓢.g.lenShare (pull X.toSpace s (k + θ)) N.lat by linarith
    have big : (1 - e) * θ * (v * X.κ * M.rank) ≤ n * 𝓢.g.lenHull (v * X.κ) Y (X.vanish fun _ => k + θ) := by
      rw [h.rank]; linarith [mul_le_mul_of_nonneg_left ((le_div_iff₀ x.unit_pos).1 lo) n.cast_nonneg]
    have ty := twist_le Y p.le
    have tn : (twist θ Y).pow (Fin n) ≤ Y.pow _ := by gcongr
    have tn' : Y.pow (Fin n) ≲ (twist θ Y).pow _ := by gcongr; within
    have a := mul_lenHull_le_pow 𝓢.g (Fin n) (by within_all : Y ≲ᵤ X.vanish fun _ => k + θ) vκ.le
    have b := lenShare_pow (ι := Fin n) 𝓢.g (ty.trans y) (k + θ)
    have c := 𝓢.g.lenShare_twist θ (X.vanish fun _ => k) Y
    have r := (𝓢.g.lenShare_mono (B := fun z => (X.vanish (fun _ => k + θ) z).pow (Fin n) ⊔ (twist θ Y).pow _) (C := fun z => (twist θ Y ⊔ sub (X.kernel z)).pow _)
      (fun z => by rw [sup_pow, sup_comm]; gcongr; exact le_sup_right) (le_refl R) ⟨θ, fun z => ((twist θ).mono rn).trans (by simp [sup_pow])⟩).trans shR
    simp only [pow_vanish, Nat.card_fin, twist_vanish] at a b c r
    have u : X.lat.pow (Fin n) ≲ᵤ vanish (X.lat.pow _) (fun z => (X.kernel z).pow _) fun _ => k + θ := by within_all
    rw [lN, lenShare_pull _ (into.trans top)]
    generalize vanish (X.lat.pow (Fin n)) (fun z => (X.kernel z).pow _) (fun _ => k + θ) = B at *
    have sum : 𝓢.g.lenShare B (s.act (ball 0) ⊔ R ⊔ (twist θ Y).pow _) ≤ 𝓢.g.lenShare B (s.act (ball 0)) + 2 * (e * θ * M.rank) := by
      grw [sup_assoc, 𝓢.g.lenShare_sup_le B (s.act _) _, 𝓢.g.lenShare_sup B R _, b, r, ← h.rank, small]
      linarith [congrArg ((n : ℝ) * ·) c]
    have := 𝓢.g.lenHull_le (v * X.κ) B (sup_le (sup_le into rn) tn)
    exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left sum vκ.le, mul_le_mul_of_nonneg_left h.unit.1 et, mul_le_mul_of_nonneg_right small p.le]) vκ
  have := w.lies; have := w.rank_pos; have := p.trans_le l; have dW : Disjoint W.sites N.sites := d.union_right o.1
  have : Lies N.sites (s.act (ball 0)) := by rw [act_eq_relImage]; sites [maps.on_sites]
  have oY : Lies X.sites Y := o.2; have dX : Disjoint W.sites X.sites := o.1
  have := ((maps.mono l).mul w dW).hull_le (Z := W.lat * Y) le_rfl (by rw [maps.act_lat w dW, ← smul_pow_eq, lN]; gcongr)
    (Space.mul_le_lat w x.1 dX le_rfl y w.lies oY) (mul_nonneg q κ0.le)
  rw [show M.toSample₂ = N.toSample₂ from rfl, ← Space.toSample_mul w vN dW, hullAt_space (w.mul vN dW), div_le_iff₀ ‹0 < Θ›]
  refine this.trans_eq ?_
  simp only [padHull, Frame.hull, toSpace_smul, κ_smul, Space.mul_rank, N, h.rank, Nat.card_fin]; field_simp

end RankTwoForms.Same.Side
