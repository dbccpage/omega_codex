import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.ModuleCopies

noncomputable section
namespace SteinbergForms.Filling.Annulus
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lifting Finset
open SteinbergRankThree (Bop)
open Divisor (hodge deg std primitive_standard)
open Nets (window)

variable [SteinbergRankThree.Datum] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {d : Fin 2 → ℝ} {D' : Divisor n}

theorem _root_.SteinbergForms.Filling.FilledFibreForms.Packing.dist_le {K : Lin} [Tensor K] [ValuedField K] {R : ℕ} {S} (P : FilledFibreForms.Packing K (Fin R) S) {u b : Bop K} {A} (ou : u.On S) (ob : b.On S)
    (o : On S A) : dist ((Bop.val u).preimage ((Bop.val P.q).preimage A)) (Bop.val (P.q * b)).ker ≤ dist ((Bop.val u).preimage A) (Bop.val b).ker / R := by
  have e := P.rank_q
  have : NeZero R := ⟨by rintro rfl; simp at e⟩
  have k (f g : Bop K) (X) : (Bop.val (f * g)).preimage X = (Bop.val g).preimage ((Bop.val f).preimage X) := Lin.Map.preimage_comp ..
  have r (X) : (Bop.val P.q).preimage X = (Bop.val P.q).preimage (X ⊓ (Bop.val P.q).range.pow Unit) := by ext; simp
  rw [← k, ← (ou.commute P.on_q disjoint_compl_right).eq, ← (ob.commute P.on_q disjoint_compl_right).eq, Lin.Map.ker, k, k, r, r (Lin.Map.preimage _ ⊥)]
  have i {f : Bop K} {X} (p : f.On S) (o : On S X) := On.indep_compl (Class.HasMap.preimage p o) (Class.HasMap.image P.on_q (On _).top)
  exact (dist_preimage_le ..).trans_eq ((dist_inf_pow (i ou o) (i ob (On S).bot)).trans (congrArg _ (eq_inv_of_mul_eq_one_right (by simpa using! e))))

variable (q d D') in
set_option maxHeartbeats 400000 in
theorem exists_model : ∃ (U : ℕ) (Γ : ℝ), ∀ L : ℕ, ∃ c : ℝ, ∀ {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {𝒜 : Annulus Y},
    𝒜.DeepStokes → 𝒜.Rich → ∀ ε ∈ Set.Ioc 0 1, ∀ {Z V} {u b : ∀ i, (Y i).Pt → Bop (K i)}, 𝒜.Cuts Z q → 𝒜.Meets V ε → (∀ i, (Y i).CutsOut (V i) ε (u i) (b i)) →
    (∀ i, (Y i).Acts (std n d) D' (b i)) → ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι) (m : ∀ i, (Y i).ImageMeasurementData (Z i) q (std n d) D' (b i)) (N : ∀ _, _),
      (∀ i, Nonempty ((m i).Copies (N i) ι L ε (c * ε))) ∧ ∀ y ≥ c * ε, (∀ i, (N i).defect U / (Fintype.card ι * (Y i).unit) < y) →
        |(N 0).number (m 0).F / (Fintype.card ι * (Y 0).unit) - (N 1).number (m 1).F / (Fintype.card ι * (Y 1).unit)| ≤ Γ * y := by
  classical
  obtain ⟨U, Γ, stokes⟩ := exists_stokes n n (Scheme.Cut.bound n q) Unit (Fin 2)
  refine ⟨U, Γ, fun L => ?_⟩
  have wide (D : Divisor n) (L) := (eventually_all_finset (window _ L)).2 fun a _ => eventually_all.2 fun j =>
    (NNReal.tendsto_coe_atTop.2 tendsto_id).eventually_ge_atTop (deg (D + hodge n a) j)
  obtain ⟨M, pM, small, narrow⟩ := ((eventually_gt_atTop (0 : NNReal)).and ((wide D' L).and (wide (std n d + std n 1) U))).exists
  let H := std n fun _ => M * n
  have pv : 0 < H.volume := Divisor.Ample.volume_pos fun _ => by simpa [H, pM] using NeZero.pos n
  refine ⟨7 * H.volume, fun {K _ _ Y 𝒜} deep rich ε ⟨pε, one⟩ Z V u b cuts ⟨lim, R, pR, meets⟩ out pb => ?_⟩
  have := NeZero.of_pos pR
  have pδ : 0 < ε / R := by positivity
  obtain ⟨η, pη, stokes⟩ := stokes deep _ pδ
  choose T₀ t₀ o₀ using fun i => (Y i).exists_sites (a := (cond · (b i) (u i))) (Bool.rec ⟨_, (out i).narrow.mem⟩ ⟨_, (pb i).mem⟩)
  choose T₁ t₁ o₁ using fun i => (lim i).exists_on
  have le₀ (i) := Set.subset_iUnion (fun i => (Y i).sites ∪ (T₀ i ∪ T₁ i)) i
  simp only [Set.union_subset_iff] at le₀
  obtain ⟨r, mr, x', V', ⟨w, nef, range, forms⟩, same⟩ := meets _ (lt_min pη pδ) _ (Set.countable_iUnion fun i => (Y i).countable.union ((t₀ i).union (t₁ i)))
  choose B pack same using same
  replace o₀ (i p y) := Bop.On.mono (o₀ i p y) (le₀ i).2.1
  choose c mc oc range using range
  obtain ⟨a, forms⟩ := Eventually.choice (r := fun θ (a : 𝒜.sec (std n w)) => _) (forms.mono fun _ h => Subtype.exists'.1 (bex_def.2 h))
  let C := std n d + ε • std n 1
  have v (D) := tendsto_volume_div D H
  have gap (a) := (v (C + hodge n a)).sub (v (C - std n w + hodge n a))
  obtain ⟨k, dvd, pk, k₁, k₂⟩ := ((frequently_atTop.2 fun k => ⟨R * k, Nat.le_mul_of_pos_left k pR, dvd_mul_right R k⟩).and_eventually <|
    (eventually_gt_atTop 0).and (((eventually_all_finset (window _ L)).2 fun a _ => (((v (D' + hodge n a)).mul_const (ε / R + ε / R + ε / R)).add
    (((v (C + hodge n a)).mul_const (ε / R + ε / R + ε / R)).add (gap a))).eventually_le_const (u := 7 * H.volume * (ε / R)) (by nlinarith)).and
      ((eventually_all_finset (window _ U)).2 fun a _ => (((v (C + hodge n a)).add (v (C - std n w + hodge n a))).eventually_le_const (u := 3 * H.volume) (by linarith)).and
        (((((v (C + hodge n a)).mul_const η).add (gap a)).const_mul 2).eventually_le_const (u := 3 * H.volume * η) (by nlinarith))))).exists
  clear v gap wide
  choose T t oT using fun i => (Y i).exists_sites (a := ![b i, u i, 𝒜.res i r, c i, fun _ => (B i).q]) (by
    simpa [Fin.forall_fin_succ] using ⟨⟨_, (pb i).mem⟩, ⟨_, (out i).narrow.mem⟩, ⟨_, (𝒜.res_mem i (by simp [Divisor.Primitive]) mr).mem⟩,
      ⟨_, mc i⟩, _, (Y i).const_mem _⟩)
  have s := Set.countable_iUnion fun i => (Y i).countable.union (t i)
  have le (i) := Set.union_subset_iff.1 (Set.subset_iUnion (fun i => (Y i).sites ∪ T i) i)
  obtain ⟨κ, _, x₀, card, m₀, z⟩ := rich.exists_grid s (fun i => (le i).1) M k
  choose z₀ p₀ free using z
  obtain ⟨ι, _, ⟨J⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (ι × Fin R ≃ κ) := ⟨Fin (k ^ (2 * (n - 1)) / R), inferInstance, Fintype.card_eq.1 (by
    simpa [card] using Nat.div_mul_cancel (dvd_pow dvd (n := 2 * (n - 1)) (by have := Nat.AtLeastTwo.one_lt (n := n); omega)))⟩
  let x (e) := ∑ j, x₀ (J (e, j)) * x' j
  let z (i e) := ∑ j, z₀ i (J (e, j)) * fun _ => (B i).w j
  have mx (e) : x e ∈ 𝒜.sec ((k : ℝ) • H) := sum_mem fun j _ => by simpa only [add_zero] using 𝒜.mul_mem (m₀ _) (x' j).2
  have pz (i e) : (Y i).Integral ((k : ℝ) • H) (z i e) ∧ Off (Y i).sites (z i e) ∧ 𝒜.res i (x e) =ᶠ[(Y i).large] z i e :=
    ⟨sum_induction _ _ (fun _ _ => .add) .zero fun j _ => (p₀ i _).1.mul (.const ((B i).norm_w j)) (add_zero _),
      .sum fun j _ => ((p₀ i _).2.1.mono (le i).1).mul (Off.mono (fun _ => (B i).on_w j) (le₀ i).1), Germ.coe_eq.1 ((map_sum (𝒜.germ i) ..).trans (.trans
        (sum_congr rfl fun j _ => Germ.coe_eq.2 ((𝒜.res_mul ..).trans ((p₀ i _).2.2.mul (pack i j)))) (map_sum (Germ.coeRingHom _) ..).symm))⟩
  have comm (i e p) : Commute (z i e) (cond p (b i) (u i)) := Commute.sum_left _ _ _ fun j _ => Commute.mul_left
    (((p₀ i _).2.1.mono (le i).2).commute (by cases p; exacts [oT i 1, oT i 0])) (Off.commute (fun _ => (B i).on_w j) (o₀ i p))
  have fix (i e) : (fun _ => (B i).q) * z i e = z i e := (mul_sum ..).trans <| sum_congr rfl fun j _ =>
    ((((p₀ i _).2.1.mono (le i).2).commute (oT i 4)).left_comm _).symm.trans (congrArg _ (funext fun _ => (B i).q_w j))
  choose T' t' oz using fun i => (Y i).exists_sites (a := z i) fun e => ⟨_, (pz i e).1.mem⟩
  replace s := s.union (Set.countable_iUnion t')
  obtain ⟨A, P, F, φ, G, long, res, pw, mem⟩ := cuts (.range (a ·) ∪ .range (r * x ·)) _ ((Set.countable_range _).union (Set.countable_range _)) s
    fun i => (le i).1.trans Set.subset_union_left
  have on (i j y) := Bop.On.mono (oT i j y) ((le i).2.trans (Set.subset_union_left (t := ⋃ i, T' i)))
  let m (i) : (Y i).ImageMeasurementData (Z i) q (std n d) D' (b i) := ⟨_, s, pb i, on i 0, ⟨⟨A, P⟩, G i⟩, F, long⟩
  replace card : (k : ℝ) ^ (2 * (n - 1)) = Fintype.card ι * R := by rw [← Fintype.card_congr J] at card; exact_mod_cast card.symm.trans (by simp)
  have pκ : (0 : ℝ) < Fintype.card ι * R := card ▸ by positivity
  have pι := pos_of_mul_pos_left pκ R.cast_nonneg
  have cancel := mul_div_cancel₀ ε (Nat.cast_ne_zero.2 pR.ne')
  simp only [card, mul_assoc _⁻¹, ← mul_sub, ← mul_add, mul_left_comm (2 : ℝ), inv_mul_le_iff₀ pκ, add_right_comm _ (hodge n _) ((k : ℝ) • H)] at k₁ k₂
  let E := (k : ℝ) • H
  let base : Option (Option ι) → Divisor n := fun | none => C + E | some none => C - std n w + E | _ => C
  have eq (j a) : ∃ w, std n w = base j + hodge n a := by rcases j with _ | _ | _ <;> exact ⟨_, by simp only [base, C, E, H, hodge, ← map_smul, ← map_add, ← map_sub]; rfl⟩
  let 𝔣 : Shape 𝒜.degrees A (Option ι) := ⟨φ, fun j a => ⟨base j + hodge n a, (eq j a).elim fun _ e => e ▸ primitive_standard _⟩, fun _ _ _ _ h => by
    obtain rfl | ⟨d, rfl, m⟩ := Lifting.Forms.hom_cases h; exacts [by simp, by simpa [Divisor.hodge_plus] using (mem _ _ m).1]⟩
  let f (θ : Option ℕ) (p : Bool) : 𝔣.Row := ⟨fun j => j.elim (θ.elim 0 (a ·)) fun e => cond p (r * x e) 0, by
    rintro (_ | e) _
    · cases θ <;> simp [𝔣, base]
    · cases p; exacts [zero_mem _, by simpa [𝔣, base] using 𝒜.mul_mem mr (mx e)], fun j _ _ _ h => by
    obtain rfl | ⟨d, -, m⟩ := Lifting.Forms.hom_cases h
    · simp
    · rcases j with _ | e; rcases θ with _ | θ
      exacts [.zero_left _, (mem _ _ m).2 _ (.inl ⟨θ, rfl⟩), p.rec (.zero_left _) ((mem _ _ m).2 _ (.inr ⟨e, rfl⟩))]⟩
  have pc (i a) : (Y i).Acts (C - std n w + E + hodge n a) (C + E + hodge n a) (c i) := .of_mem (mc i) (oc i)
  have wide (i a) : rk ((Y i).frame (C - std n w + E + hodge n a)) ≤ rk ((Y i).frame (C + E + hodge n a)) := by
    simp only [(Y i).rk_frame]; exact mul_le_mul_of_nonneg_left (Divisor.volume_le (by simpa)) (Y i).unit_pos.le
  let X (i) (p : Bool) (a) := cond p (((Y i).act (C - std n w + E + hodge n a) (C + E + hodge n a) (c i)).range ⊔ (f none true).image (𝒜.rep i) (fun D => (Y i).frame D) a)
    ((Y i).act (C - std n w + E + hodge n a) (C + E + hodge n a) (c i)).range
  have act (i) {a b s} (h : s ∈ A.hom a b) : ((m i).G.rep (C + E)).act a b s = (𝔣.rep (𝒜.rep i)).act a b s :=
    (congrArg _ (res i s)).trans ((Y i).actGerm_coe (𝒜.acts i (𝔣.mem none h)))
  have st (i) : (𝔣.rep (𝒜.rep i)).Stable (X i false) := by
    have := ((m i).G.image ⟨C - std n w + E, C + E, c i, by simpa using mc i, oc i, on i 3⟩).stable.congr (act i)
    rwa [← show _ = X i false from funext fun a => (pc i a).image_frame]
  choose N g using fun i => Piece.exists_quotient (X := X i) (((m i).G.adic (C + E)).congr (act i)) (Bool.rec (st i) ((st i).sup ((f none true).stable (𝒜.stable i))))
    fun _ => le_sup_left
  have sup {L : Type} [SemilatticeSup L] [OrderBot L] (f : Option ι → L) : univ.sup f = f none ⊔ univ.sup fun e => f (some e) := eq_of_forall_ge_iff (by simp [Option.forall])
  have zero (i) (D E : {D : Divisor n // D.Primitive}) : (Y i).act D E (𝒜.res i 0) = 0 := by simpa using (𝒜.rep i).act_add (zero_mem (𝒜.degrees.hom D E)) (zero_mem _)
  refine ⟨ι, inferInstance, inferInstance, Fintype.card_pos_iff.1 (Nat.cast_pos.1 pι), m, N, fun i => ?_, fun y ly lt => ?_⟩
  · have pr := (𝒜.res_mem i (by simp [Divisor.Primitive]) mr).mem
    have off (e) := (pz i e).2.1
    have pq := (Frames.Acts.const (Bop.On.mono (B i).on_q (Set.compl_subset_compl.2 (le₀ i).1))).mul (pb i)
    refine (m i).nonempty_copies (E := E) (w := z i) ((g i).some.congr fun h => (act i h).symm) (out i).narrow (out i).off ⟨pr, 𝒜.off_res i r⟩ (fun y => (on i 2 y).mul (on i 1 y))
      (fun e => ⟨(pz i e).1, off e, fun y => Bop.On.mono (oz i e y) fun _ m => .inr (Set.mem_iUnion_of_mem i m)⟩)
      (fun e => ⟨comm i e false, ((comm i e true).right_comm _).symm.trans (congrArg (· * _) (fix i e))⟩) pq (fun y => (on i 4 y).mul (on i 0 y)) (fun a => congrArg (_ ⊔ ·) ?_)
      (fun a l => Fibre.preimage_sup_sum (u := (z₀ i <| J ·)) (B i) (le₀ i).1 (fun _ => .of_mem (p₀ i _).1.mem ((p₀ i _).2.1.mono (le i).1) (by simp [E, H])) fun s e m =>
        by have := free i _ (D' + E + hodge n a) (add_right_comm ..) (small a l) (s.map J.toEmbedding) (J e) (by simpa); rwa [sup_map] at this)
      fun a l => (Fibre.dist_ker_le (ε := ε / R + ε / R + ε / R) (.of_mem pq.mem pq.off)
        (.of_mem ((Y i).mul_mem pr (out i).narrow.mem) (Off.mul (𝒜.off_res i r) (out i).off) (by simp [C])) (pc i a) (wide i a) ?_).trans ?_
    · refine (sup _).trans (.trans (congrArg₂ _ (by simp [f, zero]) (sup_congr rfl fun e _ => congrArg (Lin.Map.image · _) ?_)) (bot_sup_eq _))
      exact (Y i).gauss.act_congr (𝒜.acts i ((f none true).mem e a)) (.of_mem ((Y i).mul_mem pr (pz i e).1.mem) (Off.mul (𝒜.off_res i r) (off e)) (by simp [𝔣, base, E, H]))
        ((𝒜.res_mul ..).trans (.mul .rfl (pz i e).2.2))
    · refine le_trans ?_ (add_le_add_three ((range i).trans inf_le_right) (same i) (div_le_div_of_nonneg_right (out i).near R.cast_nonneg))
      rw [← Weight.div_const, ← Weight.map_add, ← Weight.map_add]; gcongr with y
      rw [Pi.mul_apply, map_mul, show ∀ (f g : (K i).Map Unit Unit) X, (f * g).preimage X = _ from fun _ _ _ => Lin.Map.preimage_comp ..]
      exact (dist_triangle ..).trans (add_le_add ((dist_preimage_le ..).trans ((dist_triangle ..).trans (add_le_add (dist_preimage_le ..) le_rfl)))
        ((B i).dist_le (o₀ i false y) (o₀ i true y) (On.mono (o₁ i y) (le₀ i).2.2)))
    · simp only [(Y i).rk_frame]; linear_combination mul_le_mul_of_nonneg_left (k₁ a l) (Y i).unit_pos.le + 7 * H.volume * (Y i).unit * Fintype.card ι * cancel
  simp only [mul_comm (Fintype.card ι : ℝ), ← div_div] at lt ⊢
  rw [← sub_div, abs_div, abs_of_pos pι, div_le_iff₀ pι, mul_assoc]
  refine stokes (F := F) (fun θ => f θ) (fun i => (g i).some) (fun i a => sup_le ((pc i a).image_le _) ((f none true).image_le (𝒜.stable i) a)) long (fun _ => pw)
    (fun _ j => j.rec (.inr rfl) fun _ => .inl rfl) (4 * H.volume * Fintype.card ι * R) (by positivity) (fun a l => ?_) (fun a l i p => ?_) _
    (by linear_combination (Fintype.card ι : ℝ) * (ly.le + 3 * (mul_pos pv pε).le + 4 * H.volume * cancel)) fun i => (div_lt_iff₀' (Y i).unit_pos).1 ((div_lt_iff₀ pι).1 (lt i))
  · have : (C + hodge n a).volume ≤ H.volume := Divisor.volume_le fun j => le_trans (by simpa [C]) ((narrow a l j).trans (by simpa [H, pM] using NeZero.one_le))
    simp only [Fintype.sum_option, 𝔣, base, sum_const, card_univ, nsmul_eq_mul]
    linear_combination (k₂ a l).1 + (Fintype.card ι : ℝ) * (this + H.volume * (Nat.one_le_cast (α := ℝ)).2 pR)
  have pu := (Y i).unit_pos
  filter_upwards [forms, tendsto_natCast_atTop_atTop.eventually (eventually_apart_sup ((pc i a).image_le ⊤) ((f none true).image_le (𝒜.lattice i).stable a)
    (δ := (Y i).unit * η * H.volume * Fintype.card ι * R) (by positivity))] with θ near add
  have ht (j) := (eq j a).elim fun _ e => e ▸ (Y i).height_standard _
  have := Fibre.apart_le (ε := η) θ.cast_nonneg (ht (some none)) (ht none) (𝒜.res_mem i ((𝔣.deg none a).2.diff (𝔣.deg (some none) a).2) ((f θ p).mem none a)) (𝒜.off_res i _) (pc i a) (wide i a)
    ((range i).trans inf_le_left) ((near i).trans (by grw [min_le_left]))
  replace := this.trans (c := θ * ((Y i).unit * (Fintype.card ι * R * (3 * H.volume * η)))) (by
    simp only [(Y i).rk_frame, base]; linear_combination θ * (Y i).unit * (k₂ a l).2)
  simp only [Nat.abs_cast]
  cases p
  · refine le_trans (le_of_eq (congrArg (apart · _) (congrArg (· ⊔ _) (by simp [Shape.Row.image, sup, f, zero]; rfl)))) (this.trans ?_)
    rw [← sub_nonneg]; ring_nf; positivity
  · refine le_trans (le_of_eq (congrArg₂ apart (congrArg (· ⊔ _) (by simp [Shape.Row.image, sup, f, zero])) (congrArg (fun V => lat (_ ⊔ V) ⊔ _) ?_)))
      ((add _ ((𝒜.lattice i).stable.image_le ((f θ true).mem none a))).trans ((add_le_add this le_rfl).trans_eq (by ring)))
    exact .symm ((GaussianFoundations.Hom.map_finsetSup ..).trans (sup_congr rfl fun _ _ => (span_act ..).trans (congrArg _ (span_lat _))))

variable {Λ : Type} {l : Filter Λ} {K : Λ → Fin 2 → Lin} [∀ j i, Tensor (K j i)] [∀ j i, ValuedField (K j i)] [∀ j i, HasRationals (K j i)] {Y : ∀ j i, Fibre n (K j i)}
  {𝒜 : ∀ j, Annulus (Y j)} {ε : Λ → ℝ}

variable (q d D') in
theorem tendsto_number (stokes : ∀ j, (𝒜 j).DeepStokes) (rich : ∀ j, (𝒜 j).Rich) (pos : ∀ j, ε j ∈ Set.Ioc 0 1) (t : Tendsto ε l (𝓝 0)) :
    ∀ {Z : ∀ j i, (Y j i).Pt → Bool} {b : ∀ j i, (Y j i).Pt → Bop (K j i)} {V : ∀ _, _}, (∀ j, (𝒜 j).Cuts (Z j) q) → (∀ j i, (Y j i).Acts (std n d) D' (b j i)) →
    (∀ j, (𝒜 j).Meets (V j) (ε j)) → (∀ j i, ∃ u, (Y j i).CutsOut (V j i) (ε j) u (b j i)) →
    (∀ i W, Tendsto (fun j => (Y j i).defect (Z j i) q (std n d) D' (b j i) W) l (𝓝 0)) →
    Tendsto (fun j => (Y j 0).number (Z j 0) q (std n d) D' (b j 0) - (Y j 1).number (Z j 1) q (std n d) D' (b j 1)) l (𝓝 0) := by
  choose U Γ C h using exists_model q d D'
  obtain ⟨L, big, small⟩ := exists_slowly (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall fun j => (pos j).1⟩) C
  intro Z b V cuts acts meets out reg
  choose ι _ _ _ m N c h using fun j => h (L j) (stokes j) (rich j) _ (pos j) (cuts j) (meets j) (fun i => (out j i).choose_spec) (acts j)
  choose r near using fun i => Fibre.ImageMeasurementData.Copies.tendsto (fun j => (c j i).some) big t small (reg i)
  have : Tendsto (fun j => (N j 0).number (m j 0).F / (Fintype.card (ι j) * (Y j 0).unit) - (N j 1).number (m j 1).F / (Fintype.card (ι j) * (Y j 1).unit)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun δ pδ => ?_
    obtain ⟨y, py, lt⟩ := exists_pos_mul_lt pδ Γ
    filter_upwards [small.eventually_le_const py, eventually_all.2 fun i => (r i U).eventually_lt_const py] with j a b
    exact (dist_zero_right _).trans_lt ((h j y a b).trans_lt lt)
  convert (this.add (near 1)).sub (near 0) using 2 <;> ring

end SteinbergForms.Filling.Annulus
