import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.DepthZero
import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Basis
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
import Gln.Motives.AbelianVarieties.Shtukas.Statement.LangTheorem

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Lang
open Filter Function Fibre Finset Module Shtuka

variable [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] {W : HeightedPlaceSystem}

section
variable {I : Index} {R O Q : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [Module.Free R O] [Module.Finite R O]
  [Nontrivial O] [AddCommGroup Q] [Module R Q] [Module.Free R Q] [Module.Finite R Q] {V : I → GalRep R O}
  {g : I → O →ₗ[R] Q} {ω : I → W.Place} {T : ℝ}

theorem negligible_zero (s : I → ℝ) : I.Negligible (0 / s) := (Index.SizeLE.zero 0).cast (by simp) le_rfl

theorem goodPlace {v σ} (a : Anchored W V v σ ω) : GoodPlace W V ω ∧ ∀ᶠ i in I.𝒰,
    W.char (ω i) = (v i).p ∧ (V i).ρ (W.frob (ω i)) = (V i).conj (σ i) ((V i).ρ (v i).frob) := by
  have h : ∀ᶠ i in I.𝒰, W.char (ω i) = (v i).p ∧ W.frob (ω i) ∈ (V i).G ∧
      (V i).ρ (W.frob (ω i)) = (V i).conj (σ i) ((V i).ρ (v i).frob) := by
    filter_upwards [a.prime, a.notMem, a.mem, a.frob, a.pri] with i a b c d e using (V i).anchored_frob a b c d e
  exact ⟨⟨⟨(h.and a.prime).mono fun _ h => h.1.1 ▸ h.2, (h.and a.notMem).mono fun _ h => h.1.1 ▸ h.2,
    a.moderate.congr (h.mono fun _ h => by rw [h.1])⟩, h.mono fun _ h => h.2.1⟩, h.mono fun _ h => ⟨h.1, h.2.2⟩⟩

theorem fixed_of_period (zf : ZFacts W V) (good : GoodPlace W V ω) (onto : ∀ᶠ i in I.𝒰, Surjective (g i))
    (comm : ∀ᶠ i in I.𝒰, ∀ z, g i z = 0 → Commute ((V i).ρ (W.frob (ω i))) z)
    (h : ∃ ν₀, ∀ n t ν, I.PowSize R n ν → ν₀ ≤ ν → t ≤ n → I.PowSize R t T →
      ∀ s : I → ℝ, (∀ i, 1 ≤ s i) → (∀ᶠ i in I.𝒰, s i ≤ W.char (ω i)) →
      (W.fibre I ω 0).partMod (Z W V s) g n t = (W.fibre I ω 0).partMod (Z W V 1) g n t) :
    Fixed (W.fibre I ω 0) (Z W V) g T := by
  obtain ⟨ν₀, h⟩ := h
  filter_upwards [eventually_ge_atTop ν₀] with ν big n t hn le ht s hs
  have st {s : I → ℝ} (p : ∀ᶠ i in I.𝒰, 0 < s i) : (W.fibre I ω 0).State fun i => Z W V s i (n i) (t i) :=
    ((zf.lattice (s := fun i => if 0 < s i then s i else 1) 0 (fun i => by split_ifs <;> simp [*]) good).state hn.modulus le).congr
      (.of_eq (p.mono fun i h => by simp only [Z, h, if_true]))
  have key {s s' : I → ℝ} (p : ∀ᶠ i in I.𝒰, 0 < s i) (p' : ∀ᶠ i in I.𝒰, 0 < s' i) {f : I → O →ₗ[R] O}
      (b : (W.fibre I ω 0).Bdd (Z W V s) (Z W V s') f 0) (e : ∀ᶠ i in I.𝒰, ∀ z, g i z = 0 → f i z = z) :
      (W.fibre I ω 0).partMod (Z W V s) g n t ≤ (W.fibre I ω 0).partMod (Z W V s') g n t := by
    refine le_inf (fun y m => ?_) inf_le_right
    have := hom_eq_zero_of_ker (g := fun i => Res.map (n i) (f i) - .id _) ((e.and onto).mono fun i ⟨e, su⟩ =>
      Res.mk_surjective.forall.2 fun z k => by
        obtain ⟨u, k⟩ := Res.mk_eq_zero.1 k
        obtain ⟨u, rfl⟩ := su u
        have := e (z - (Adic.L R : R) ^ n i • u) (by rw [map_sub, map_smul, k]; exact sub_self _)
        rw [(Res.mk_eq_mk (x' := z - (Adic.L R : R) ^ n i • u)).2 ⟨u, (sub_sub_cancel ..).symm⟩, AddMonoidHom.sub_apply, Res.map_mk, this]
        exact sub_self _) m.2
    rw [hom_sub, hom_id, sub_eq_zero] at this
    exact this ▸ ((st p).mor_iff (st p')).1 (b n t t hn.modulus le le (by simpa using (ht.div ht).sizeLE)) y m.1
  have pos {s : I → ℝ} (hs : ∀ i, 0 < s i) (j : I → ℕ) : ∀ᶠ i in I.𝒰, 0 < (W.char (ω i) : ℝ) ^ j i * s i :=
    good.prime.mono fun i h => mul_pos (pow_pos (Nat.cast_pos.2 h.pos) _) (hs i)
  have per {s : I → ℝ} (hs : ∀ i, 0 < s i) (j : I → ℕ) :
      (W.fibre I ω 0).partMod (Z W V fun i => (W.char (ω i) : ℝ) ^ j i * s i) g n t = (W.fibre I ω 0).partMod (Z W V s) g n t := by
    have f := zf.frob j hs good (negligible_zero s)
    have e : ∀ᶠ i in I.𝒰, ∀ z, g i z = 0 → (V i).conj (W.frob (ω i) ^ j i) z = z := by
      filter_upwards [comm, good.degOne] with i c m z k
      induction j i with
      | zero => rw [pow_zero, GalRep.conj_one]; rfl
      | succ j ih => rw [pow_succ, (V i).conj_mul (pow_mem m _) m, LinearMap.comp_apply, ((V i).conj_eq_self m).2 (c z k), ih]
    refine (key (pos hs j) (.of_forall hs) f.1 e).antisymm (key (.of_forall hs) (pos hs j) f.2 ?_)
    filter_upwards [e, good.degOne] with i e m z k
    exact (congrArg _ (e z k).symm).trans ((V i).conj_inv_conj (pow_mem m _) z)
  obtain ⟨z, hz⟩ := I.skolem (good.prime.mono fun i h => exists_mem_Ico_zpow (hs i) (Nat.one_lt_cast.2 h.one_lt))
  let s' i := max (s i / (W.char (ω i) : ℝ) ^ z i) 1
  have e : ∀ᶠ i in I.𝒰, s' i ≤ W.char (ω i) ∧ (W.char (ω i) : ℝ) ^ (-z i).toNat * s i = (W.char (ω i) : ℝ) ^ (z i).toNat * s' i := by
    filter_upwards [hz, good.prime] with i m p
    have p : (0 : ℝ) < W.char (ω i) := Nat.cast_pos.2 p.pos
    simp only [s', max_eq_left ((one_le_div (zpow_pos p _)).2 m.1)]
    refine ⟨(div_le_iff₀' (zpow_pos p _)).2 (zpow_add_one₀ p.ne' _ ▸ m.2.le), ?_⟩
    rw [← congrArg ((W.char (ω i) : ℝ) ^ ·) (z i).toNat_sub_toNat_neg, zpow_sub₀ p.ne', zpow_natCast, zpow_natCast]
    field_simp
  rw [← h n t ν hn big le ht s' (fun _ => le_max_right ..) (e.mono fun _ h => h.1), ← per hs fun i => (-z i).toNat,
    ← per (s := s') (fun _ => lt_max_of_lt_right one_pos) fun i => (z i).toNat]
  exact congrArg (· ⊓ _) (N_congr (st (pos hs _)) (.of_eq (e.mono fun i h => by simp only [Z, h.2])))

theorem one_place (hC : Count.CountTheorem) (zf : ZFacts W V) (good : GoodPlace W V ω) (onto : ∀ᶠ i in I.𝒰, Surjective (g i))
    (cl : (W.fibre I ω 0).Closed (Z W V 1) g) (hT : 0 < T) (fix : Fixed (W.fibre I ω 0) (Z W V) g T) :
    ∃ (k : ℕ) (x : Fin k → I → O) (τ : Fin k → ℝ), I.Independent R x ∧ (∀ j, (W.fibre I ω 0).Vec (Z W V 1) (x j) (τ j)) ∧
      (∀ j, ∀ᶠ i in I.𝒰, g i (x j i) = 0) ∧ (∀ j, τ j ∈ Set.Ico 0 T) ∧
      (W.fibre I ω 0).hdim ((W.fibre I ω 0).part (Z W V 1) g T) ≤ ∑ j, (T - τ j) :=
  have l (s) (hs) := zf.lattice (s := s) 0 hs good
  exists_basis (internal_zero W ω) (l 1 fun _ => one_pos) cl onto hT fun _ m =>
    many_of_fixed hC W ω l zf.average cl onto m.1.le (fix.mono l m.2)

theorem vec_of_near {S : I → System} {φ : Fibre I S} {Y : ∀ i, (S i).Boxes R O} {y : I → O} {a : ℝ} (l : φ.IsLattice Y)
    (hT : 0 ≤ T) (lt : a < T) (h : ∀ᶠ ν in atTop, ∀ n, I.PowSize R n ν → Near φ Y n y (T - a) T) : φ.Vec Y y a := by
  refine (isLattice_β R).bdd_of_ball l (sub_pos.2 lt) fun c hc => mem_ball.2 fun m t hm le ht => ?_
  rw [sub_add_cancel, max_eq_left hT] at ht
  obtain ⟨μ, hm⟩ := hm.exists_powSize R
  obtain ⟨n, ν, hn, h, lt⟩ := I.exists_large R (h.and (eventually_gt_atTop μ))
  obtain ⟨z, hz, e⟩ := (h n hn).mono l hn hm lt le_rfl c hc
  exact e ▸ proj_mem_N l hm.modulus le ht hz

theorem independent_of_map {κ : Type} [Fintype κ] {x y : κ → I → O} (h : I.Independent R y) (f : I → O →ₗ[R] O)
    (e : ∀ᶠ i in I.𝒰, ∀ j, f i (x j i) = y j i) : I.Independent R x := fun m mod z =>
  h m mod ((z.map f).congr (e.mono fun i e => by simp only [map_sum, map_zsmul, e]))

theorem transport {k : ℕ} {x : Fin k → I → O} {τ : Fin k → ℝ} {v σ σ' ω' Δ} (zf : ZFacts W V) (a : Anchored W V v σ ω)
    (a' : Anchored W V v σ' ω') (hΔ : I.Negligible Δ) (onto : ∀ᶠ i in I.𝒰, Surjective (g i))
    (comm : ∀ᶠ i in I.𝒰, ∀ z, g i z = 0 → Commute ((V i).ρ (v i).frob) z)
    (hT : 0 ≤ T) (fix : Fixed (W.fibre I ω 0) (Z W V) (fun i => g i ∘ₗ (V i).conj (σ i)⁻¹) T)
    (cl : (W.fibre I ω 0).Closed (Z W V 1) fun i => g i ∘ₗ (V i).conj (σ i)⁻¹)
    (ind : I.Independent R x) (z : ∀ j i, g i (x j i) = 0) (lt : ∀ j, τ j ∈ Set.Ico 0 T)
    (vec : ∀ j, (W.fibre I ω 0).Vec (Z W V 1) (fun i => (V i).conj (σ i) (x j i)) (τ j))
    (vol : (W.fibre I ω 0).hdim ((W.fibre I ω 0).part (Z W V 1) (fun i => g i ∘ₗ (V i).conj (σ i)⁻¹) T) ≤ ∑ j, (T - τ j)) :
    (W.fibre I ω' Δ).Spans (Z W V 1) (fun i => g i ∘ₗ (V i).conj (σ' i)⁻¹) (fun j i => (V i).conj (σ' i) (x j i)) τ T := by
  have one : ∀ i : I, 0 < (1 : I → ℝ) i := fun _ => one_pos
  have l {s} (hs) := zf.lattice (s := s) 0 hs (goodPlace a).1
  have l' {s} (hs) (Δ) := zf.lattice (s := s) Δ hs (goodPlace a').1
  have zσ {σ} {ω} (a : Anchored W V v σ ω) (j) : ∀ᶠ i in I.𝒰, (g i ∘ₗ (V i).conj (σ i)⁻¹) ((V i).conj (σ i) (x j i)) = 0 :=
    a.mem.mono fun i m => by rw [LinearMap.comp_apply, (V i).conj_inv_conj m, z]
  have ind' : I.Independent R fun j i => (V i).conj (σ' i) (x j i) :=
    independent_of_map ind (fun i => (V i).conj (σ' i)⁻¹) (a'.mem.mono fun i m _ => (V i).conj_inv_conj m _)
  have vec' {s Δ : I → ℝ} (hs : ∀ i, 0 < s i) (hΔ : I.Negligible (Δ / s)) (j) :
      (W.fibre I ω' Δ).Vec (Z W V s) (fun i => (V i).conj (σ' i) (x j i)) (τ j) := by
    refine vec_of_near (l' hs Δ) hT (lt j).2 ?_
    filter_upwards [fix, eventually_ge_atTop T] with ν fix big n hn
    obtain ⟨t, le, ht⟩ := hn.exists_pow_le hT big
    obtain ⟨b, lb, hb⟩ := hn.exists_pow_le (sub_pos.2 (lt j).2).le ((sub_le_self _ (lt j).1).trans big)
    refine (near_iff (l' hs Δ) hn.modulus lb le hb ht).2 (zf.vector a a' (comm.mono fun i h => h _ (z j i)) hn.modulus lb le
      (fun s hs => (near_iff (l hs) hn.modulus lb le hb ht).1 fun c hc => (l hs).balls.map_proj hn.modulus le ht |>.ge ?_) s Δ hs hΔ)
    have m := times_mem (T := T) (l one) (vec j) (zσ a j) hc (by simp)
    exact ((fix n t hn le ht s hs).ge ⟨proj_mem_N (l one) hn.modulus le ht m.1,
      (proj_act ..).symm.trans ((congrArg _ m.2).trans (map_zero _))⟩).1
  obtain ⟨n, ν, hn, fix, dm, big⟩ := I.exists_large R (fix.and ((dim_partMod (l one) cl T).and (eventually_ge_atTop T)))
  obtain ⟨t, le, ht⟩ := hn.exists_pow_le hT big
  have rk := zf.rank (f := fun i => Res.map (n i) (g i)) (d := finrank R O * T - ∑ j, (T - τ j)) a a' hn.modulus le ?_
  · simp only [← Res.map_comp] at rk
    have rk := rk (fun s hs => by
        rw [eq_sub_of_add_eq (rk_add_dim (l hs) hn.modulus le ht), fix n t hn le ht s hs, dm n t hn le ht]; gcongr)
      (fun s hs => by
        rw [eq_sub_of_add_eq (rk_add_dim (l' hs 0) hn.modulus le ht)]
        exact sub_le_sub_left (volume_le (l' hs 0) ind' (vec' hs (negligible_zero s)) (zσ a') (fun j => (lt j).2.le) hn le ht) _) 1 one
    have := rk.ge.trans ((W.fibre_finer ω' (Δ := Δ) (Δ' := 0) 0 le_rfl (by simp)).rk_le ((l' one Δ).state hn.modulus le) _)
    rw [eq_sub_of_add_eq (rk_add_dim (l' one Δ) hn.modulus le ht), sub_le_sub_iff_left, ← hdim_nearPart_eq_dim_partMod (l' one Δ) hn le ht] at this
    exact spans_of_le (l' one Δ) ind' (vec' one (by simpa using hΔ)) (zσ a') (fun j => (lt j).2.le) hn.modulus this
  · filter_upwards [comm, onto, a.frob] with i c su m
    refine Res.mk_surjective.forall.2 fun y k => ?_
    obtain ⟨u, k'⟩ := Res.mk_eq_zero.1 k
    obtain ⟨u, rfl⟩ := su u
    rw [(Res.mk_eq_mk (x' := y - (Adic.L R : R) ^ n i • u)).2 ⟨u, (sub_sub_cancel ..).symm⟩] at k ⊢
    rwa [Res.map_mk, ((V i).conj_eq_self m).2 (c _ (by rw [map_sub, map_smul, k']; exact sub_self _))]

end

variable [W.HasShtukas] (hC : Count.CountTheorem)
include hC

theorem hasLang : W.HasLang where
  isBasis l onto h lt rank := isBasis l onto h rank fun j => (lt j).le
  lang {I R O Q _ _ _ _ _ _ _ _ V tr g v σ ω T} sm a onto comm hT cl h := by
    classical
    have := sm.free; have := sm.finite; have := sm.nontrivial
    have zf := HeightedPlaceSystem.HasShtukas.zFacts (W := W) sm
    obtain ⟨good, e⟩ := goodPlace a
    have onto' : ∀ᶠ i in I.𝒰, Surjective (g i ∘ₗ (V i).conj (σ i)⁻¹) :=
      (onto.and a.mem).mono fun i h => h.1.comp (LeftInverse.surjective ((V i).conj_inv_conj h.2))
    have fix := fixed_of_period (T := T) zf good onto' (by
        filter_upwards [comm, e, a.mem] with i c e m z k
        have := (c _ k).map ((V i).conjEquiv m)
        rwa [GalRep.conjEquiv_apply, GalRep.conjEquiv_apply, (V i).conj_conj_inv m, ← e.2] at this)
      (h.imp fun _ h n t ν hn big le ht s lo hi => h n t ν hn big le ht s lo ((hi.and e).mono fun _ h => h.2.1 ▸ h.1))
    obtain ⟨k, y, τ, ind, vec, z, lt, vol⟩ := one_place hC zf good onto' cl hT fix
    have l := zf.lattice (s := 1) 0 (fun _ => one_pos) good
    let x j i := if g i ((V i).conj (σ i)⁻¹ (y j i)) = 0 then (V i).conj (σ i)⁻¹ (y j i) else 0
    have zx (j) (i) : g i (x j i) = 0 := by
      simp only [x]; split_ifs with h
      exacts [h, map_zero _]
    have xy (j) : ∀ᶠ i in I.𝒰, (V i).conj (σ i) (x j i) = y j i := ((z j).and a.mem).mono fun i h =>
      (congrArg _ (if_pos h.1)).trans ((V i).conj_conj_inv h.2 _)
    refine ⟨k, x, τ, by simpa using card_le_rank l onto' ind vec z, zx, lt, le_antisymm ?_ vol, fun σ' ω' Δ a' hΔ =>
      transport zf a a' hΔ onto comm hT.le fix cl (independent_of_map ind _ (eventually_all.2 xy)) zx lt
        (fun j => (vec j).of_eq ((xy j).mono fun _ => Eq.symm)) vol⟩
    rw [← hdim_spanned_eq_sum l vec ind fun j => (sub_pos.2 (lt j).2).le]
    exact (inside_spanned l vec _).hatDimension_mono ((l.inside T).inf_closed cl) (spanned_le l vec z (by simp))

theorem theoremE : LangTheoremOverIntegers W := by
  intro I R O Q _ _ _ _ _ _ _ _ V tr g ω sm good onto comm cl h
  have := sm.free; have := sm.finite; have := sm.nontrivial
  have zf := HeightedPlaceSystem.HasShtukas.zFacts (W := W) sm
  have l := zf.lattice (s := 1) 0 (fun _ => one_pos) good
  choose k x τ ind vec z lt vol using fun T : Set.Ioi (0 : ℝ) =>
    one_place hC zf good onto cl T.2 (fixed_of_period zf good onto comm (h T T.2))
  have bd : BddAbove (Set.range k) := ⟨finrank R O, Set.forall_mem_range.2 fun T =>
    le_of_add_le_left (by simpa using card_le_rank l onto (ind T) (vec T) (z T))⟩
  obtain ⟨A, hA⟩ := Nat.sSup_mem (Set.range_nonempty k) bd
  refine ⟨k A, x A, τ A, fun T' => ?_⟩
  obtain ⟨T, le, le'⟩ : ∃ T : Set.Ioi (0 : ℝ), A.1 ≤ T ∧ T' ≤ T := 
    ⟨⟨max A.1 T', Set.mem_Ioi.2 (lt_max_of_lt_left (Set.mem_Ioi.1 A.2))⟩, by simp⟩
  obtain ⟨n, ν, hn, dm, big⟩ := I.exists_large R ((dim_partMod l cl T).and (eventually_ge_atTop T.1))
  obtain ⟨t, lt', ht⟩ := hn.exists_pow_le (le_of_lt T.2) big
  refine (spans_of_le l (ind A) (vec A) (z A) (fun j => (lt A j).2.le.trans le) hn.modulus ?_).mono le' l
  rw [hdim_nearPart_eq_dim_partMod l hn lt' ht, dm n t hn lt' ht]
  have low := (inside_spanned l (vec T) fun j => max (A - τ T j) 0).hatDimension_mono ((l.inside A).inf_closed cl) <|
    Finset.sup_le fun j _ => AddSubgroup.map_le_iff_le_comap.2 fun c m => by
      obtain p | p := le_total 0 (A - τ T j)
      · exact times_mem l (vec T j) (z T j) m (by simp [max_eq_left p])
      · exact (isLattice_β R).eq_zero_of_nonpos m (max_le p le_rfl) ▸ zero_mem _
  rw [hdim_spanned_eq_sum l (vec T) (ind T) fun _ => le_max_right ..] at low
  have low := ((sum_le_sum fun j _ => le_max_left ..).trans low).trans (vol A)
  have kk : (k T : ℝ) ≤ k A := Nat.cast_le.2 (hA ▸ le_csSup bd ⟨T, rfl⟩)
  refine (vol T).trans ?_
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at low ⊢
  nlinarith

end ShtukaTheory.Lang
