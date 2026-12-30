import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Fibre

noncomputable section
namespace RankTwoForms.Integers.Orbits.Ordinary
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Finset Lin.Sub
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] (𝒜 : Ordinary Q R K) [PolyClosed R] [Q.Linear]
  {κ α : Type} [Finite κ] {s t : Finset α} {m : α → τ → Qbar[X]} {μ : α → ℝ} {A : α → K.Sub Unit} {v : ℝ}

theorem inf_ker_eq (q : ∀ a ∈ t, IsMonic R Q (m a) (μ a)) (c : (t : Set α).Pairwise fun a b => Coprime 𝒜.toActs (m a) (m b)) (l : ∑ a ∈ t, μ a ≤ Nat.card κ) :
    (t.inf fun a => (𝒜.rem κ (m a)).ker) = (𝒜.rem κ fun i => ∏ a ∈ t, m a i).ker := by
  have r {f d} (q : IsMonic R Q f d) (l : d ≤ Nat.card κ) : rk (𝒜.rem κ f).ker = Nat.card κ - d := by
    have := 𝒜.rk_cond (Y := ⊥) q l (Class.bot _)
    rwa [Acts.cond, show (⊥ : K.Sub Unit).pow κ = ⊥ from rk_eq_zero.1 (by simp [rk_bot]), rk_bot, sub_zero, mul_one] at this
  induction t using Finset.cons_induction with
  | empty => exact (eq_of_le_of_rk_le le_top (by rw [r (.prod q) l]; simp)).symm
  | cons a t n ih =>
    have u := IsMonic.prod q
    have w := IsMonic.prod fun b m => q b (mem_cons_of_mem m)
    have x := q a (mem_cons_self ..)
    have e := r u l
    rw [sum_cons] at l e
    rw [inf_cons, ih (fun b m => q b (mem_cons_of_mem m)) (c.mono (by simp)) (by linarith [x.nonneg])]
    have k {f d} (q : IsMonic R Q f d) (d : ∀ i, f i ∣ ∏ b ∈ cons a t n, m b i) : (𝒜.rem κ fun i => ∏ b ∈ cons a t n, m b i).ker ≤ (𝒜.rem κ f).ker := fun y h => by
      rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at h ⊢; rw [← 𝒜.rem_rem q u (.of_forall d), h, map_zero]
    refine (eq_of_le_of_rk_le (le_inf (k x (by simp)) (k w (by simp))) ?_).symm
    have := rk_sup_add_inf (𝒜.rem κ (m a)).ker (𝒜.rem κ fun i => ∏ a ∈ t, m a i).ker
    rw [(Coprime.prod (fun b m => (q b (mem_cons_of_mem m)).poly) fun b m => c (by simp) (by simp [m]) (ne_of_mem_of_not_mem m n).symm).ker_sup_ker x w l,
      rk_top, r x (by linarith [w.nonneg]), r w (by linarith [x.nonneg])] at this
    linarith

variable (q : ∀ a ∈ t, IsMonic R Q (m a) (μ a)) (c : (t : Set α).Pairwise fun a b => Coprime 𝒜.toActs (m a) (m b)) (e : ∑ a ∈ t, μ a = v) (l : v ≤ Nat.card κ)
  (o : ∀ a, On 𝒜.sitesᶜ (A a))

include q c e l o in
theorem rk_sections_le : rk (𝒜.polys κ v ⊓ t.inf fun a => 𝒜.cond κ (m a) (A a)) ≤ ∑ a ∈ t, μ a * rk (A a) := by
  subst e
  have b : (⊥ : K.Sub Unit).pow κ = ⊥ := rk_eq_zero.1 (by simp [rk_bot])
  have z : (𝒜.polys κ (∑ a ∈ t, μ a) ⊓ t.inf fun a => 𝒜.cond κ (m a) ⊥) = ⊥ := by
    simp only [Acts.cond, b, 𝒜.inf_ker_eq q c l]
    exact le_bot_iff.1 fun x h => 𝒜.rem_of_mem (.prod q) h.1 ▸ Lin.Map.mem_preimage.1 h.2
  rw [← excess_bot₂, ← z]; grw [excess_inf_inf]; rw [excess_self₃, zero_add]
  have k (a) (h : a ∈ t) : exc (𝒜.cond κ (m a) (A a)) (𝒜.cond κ (m a) ⊥) = μ a * rk (A a) := by
    have l := (single_le_sum (fun a h => (q a h).nonneg) h).trans l
    rw [excess_of_ge₂ (by rw [Acts.cond, b]; exact Lin.Map.preimage_mono _ bot_le), 𝒜.rk_cond (q a h) l (o a), 𝒜.rk_cond (q a h) l (Class.bot _), rk_bot]; ring
  clear z l c q
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [inf_cons, inf_cons, sum_cons]; grw [excess_inf_inf, ih fun b m => k b (mem_cons_of_mem m), k a (mem_cons_self ..)]

include c e l o in
theorem excess_relImage_le₂ (q : ∀ a ∈ s, IsMonic R Q (m a) (μ a)) (h : t ⊆ s) {T : K.Sub (Unit ⊕ Unit)} (oT : On 𝒜.sitesᶜ T) :
    exc (𝒜.polys κ v) (s.inf fun a => 𝒜.cond κ (m a) (T.relImage (A a))) ≤
      exc (𝒜.polys κ v) (s.inf fun a => 𝒜.cond κ (m a) (A a)) + ∑ a ∈ t, μ a * (rk (A a) - rk (T.relImage (A a))) := by
  have z : 0 ≤ v := e ▸ sum_nonneg fun a m => (q a (h m)).nonneg
  obtain ⟨U, u⟩ : ∃ U : K.Sub (κ ⊕ κ), ∀ x y, U.Rel x y ↔ ∀ k, T.Rel (fun _ => x k) fun _ => y k :=
    ⟨inter fun k : κ => T.comap (.prod (.pull fun _ => k) (.pull fun _ => k)), fun x y => Lin.Sub.mem_inter.trans (forall_congr' fun k => rel_comap_prod.trans (by simp))⟩
  have st {S} (p : IsOper R S) {x y} (r : U.Rel x y) : U.Rel (𝒜.oper κ κ S x) (𝒜.oper κ κ S y) := (u ..).2 fun k => by
    have := mem_right.1 (𝒜.oper_mem_right (κ := κ) (κ' := κ) p (𝒜.stable oT) (x := fun j => Sum.elim (fun _ => x j.1) (fun _ => y j.1) j.2) (mem_right.2 ((u ..).1 r))) k
    rw [Lin.Sub.Rel]; convert this using 1; ext (_ | _) <;> simp
  set Γ := 𝒜.polys κ v ⊓ s.inf fun a => 𝒜.cond κ (m a) (A a)
  have le {a} (n : a ∈ s) : Γ ≤ 𝒜.cond κ (m a) (A a) := inf_le_right.trans (Finset.inf_le n)
  have ind {Y : K.Sub Unit} (y : On 𝒜.sitesᶜ Y) : rk (𝒜.polys κ v ⊓ Y.pow κ) = v * rk Y := by rw [rk_inf_pow ⟨_, 𝒜.on_polys, y⟩, 𝒜.rk_polys z l]
  have mono {a Y Z} (k : Y ≤ Z) : 𝒜.cond κ (m a) Y ≤ 𝒜.cond κ (m a) Z := Lin.Map.preimage_mono _ fun x h => Lin.Sub.mem_pow.2 fun i => k (Lin.Sub.mem_pow.1 h i)
  have oN : On 𝒜.sitesᶜ (T.comap .inl) := Class.comap _ oT
  have oD : On 𝒜.sitesᶜ (T.map .fst) := Class.map _ oT
  have a := (rk_mono (a := Γ ⊓ (T.comap .inl).pow κ) (le_inf (inf_le_left.trans inf_le_left) (Finset.le_inf fun a n x k => Lin.Map.mem_preimage.2 <|
    Lin.Sub.mem_pow.2 fun i => Lin.Sub.mem_inf.2 ⟨Lin.Sub.mem_pow.1 (Lin.Map.mem_preimage.1 (le (h n) k.1)) i, Lin.Sub.mem_pow.1 (𝒜.oper_mem (q a (h n)).rem (𝒜.stable oN) k.2) i⟩))).trans
      (𝒜.rk_sections_le (fun a m => q a (h m)) c e l fun a => Class.inf _ (o a) oN)
  have b := (rk_mono (a := Γ ⊔ 𝒜.polys κ v ⊓ (T.map .fst).pow κ) (le_inf (sup_le inf_le_left inf_le_left) (Finset.le_inf fun a n => sup_le ((le (h n)).trans (mono le_sup_left))
    fun x k => mono le_sup_right (Lin.Map.mem_preimage.2 (𝒜.oper_mem (q a (h n)).rem (𝒜.stable oD) k.2))))).trans
      (𝒜.rk_sections_le (fun a m => q a (h m)) c e l fun a => Class.sup _ (o a) oD)
  have i : U.comap .inr = (T.comap .inr).pow κ := by ext; simp [← relImage_bot, u, Pi.zero_def]
  have r := rk_relImage U Γ
  rw [i, show U.comap .inl = (T.comap .inl).pow κ by ext; simp [← relPreimage_bot, u, Pi.zero_def], show U.map .fst = (T.map .fst).pow κ by
    ext; simp only [mem_map_fst, Lin.Sub.mem_pow, u]; exact ⟨fun ⟨_, h⟩ k => ⟨_, h k⟩, fun h => ⟨fun k => (h k).choose (), fun k => (h k).choose_spec⟩⟩] at r
  have up : U.relImage Γ ≤ 𝒜.polys κ v ⊔ (T.comap .inr).pow κ := fun y h => by
    obtain ⟨x, n, r⟩ := mem_relImage.1 h
    have k : U.Rel x (𝒜.cut κ v y) := (𝒜.mem_polys.1 n.1) ▸ st (.jet .zero _) r
    exact Lin.Sub.mem_sup.2 ⟨_, 𝒜.jet_mem_polys .zero v y, y - 𝒜.cut κ v y, by rw [← i, ← relImage_bot]; simpa using r.sub k, add_sub_cancel ..⟩
  have low : U.relImage Γ ≤ s.inf fun a => 𝒜.cond κ (m a) (T.relImage (A a)) := Finset.le_inf fun a n y h =>
    let ⟨x, k, r⟩ := mem_relImage.1 h
    Lin.Map.mem_preimage.2 (Lin.Sub.mem_pow.2 fun i => mem_relImage.2 ⟨_, Lin.Sub.mem_pow.1 (Lin.Map.mem_preimage.1 (le n k)) i, (u ..).1 (st (q a n).rem r) i⟩)
  refine (excess_mono₃ le_sup_left low).trans ((excess_of_ge₂ up).trans_le ?_)
  have f (a) : rk (A a) - rk (T.relImage (A a)) = rk (A a ⊔ T.map .fst) + rk (A a ⊓ T.comap .inl) - rk (T.map .fst) - rk (T.comap .inr) := by
    linarith [rk_relImage T (A a), rk_sup_add_inf (A a) (T.map .fst)]
  simp only [f, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, e]
  have d := rk_sup_add_inf Γ (𝒜.polys κ v ⊓ (T.map .fst).pow κ)
  rw [← inf_assoc Γ, inf_of_le_left (a := Γ) inf_le_left] at d
  linarith [rk_sup_add_inf (𝒜.polys κ v) ((T.comap .inr).pow κ), ind oD, ind (Class.comap _ oT (f := .inr)), excess_eq_rank_sub_rank_inf₂ (𝒜.polys κ v) (s.inf fun a => 𝒜.cond κ (m a) (A a))]

end RankTwoForms.Integers.Orbits.Ordinary
