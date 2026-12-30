import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.LatticeSums
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.WebExactness

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam Forests MeasureTheory Function Filter
open scoped NNReal

theorem _root_.SteinbergRankThree.Lam.KosExact.exists_sub_mem {R V T ι : Type*} [Ring R] [AddCommGroup V] [Module R V] [SetLike T V] [AddSubgroupClass T V] [LinearOrder ι]
    {q : ι → Module.End R V} {A M N I : Finset ι → T} (a : KosExact q A) (m : KosExact q M) (n : KosExact q N) (i : KosExact q I)
    (c : ∀ a b, Commute (q a) (q b)) (inf : ∀ S x, x ∈ I S ↔ x ∈ M S ∧ x ∈ N S) (le : ∀ S x, x ∈ M S ∨ x ∈ N S → x ∈ A S)
    (up : ∀ X ∈ [M, N], ∀ S, ∀ c ∈ S, ∀ x ∈ X (S.erase c), q c x ∈ X S) {s} (o : s ∈ A ∅) (h : ∀ c, ∃ x ∈ M {c}, q c s - x ∈ N {c}) :
    ∃ x ∈ M ∅, s - x ∈ N ∅ := by
  let z (S : Finset ι) := if S.card + 1 = 1 then s else 0
  have this (S) : ∃ x ∈ M S, kos q z S - x ∈ N S := by
    rw [kos_ite (· = 1)]; split_ifs with o
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 o; simpa using h a
    · exact ⟨0, by simp⟩
  choose x u v using this
  obtain ⟨y, w, e⟩ := m.quot i (fun S x h => ((inf S x).1 h).1) c u fun S => (inf ..).2 ⟨kos_mem fun c k => up M (by simp) S c k _ (u _), by
    simpa [kos_sub, kos_kos c] using kos_mem (f := kos q z - x) fun c k => up N (by simp) S c k _ (v _)⟩
  exact ⟨y ∅, w _, a.mem n (fun _ _ h => le _ _ (.inr h)) c (sub_mem o (le _ _ (.inl (w _)))) fun a => by
    simpa [z] using add_mem (v {a}) ((inf ..).1 (e {a})).2⟩

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P]
  [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H] [IsLamination P Δ H] {p : Polarisation P Δ} {j : Cocycle σ P Δ} {ρ : σ → H → P → ℝ≥0}
  {B : Bool → σ → H → P → ℝ≥0}

variable (p B) in
structure AreCoprime : Prop where
  isWeight (k) : IsWeight (B k)
  le_one (k i g z) : B k i g z ≤ 1
  one (i g z) : ∃ k, B k i g z = 1
  zeros : ∃ X : Bool → Set (H × P), (∀ k, ZerosIn p (B k) (X k)) ∧ ∀ x, ∃ k, x ∉ X k

theorem areCoprime_logWeight {a b : Map P Δ H Hs Γ G} (x : a.TameCanon p) (y : b.TameCanon p) {ψ : Bool → Gt → ℝ} (h : ∀ k, IsLogEdge (ψ k))
    (d : Disjoint (support (ψ true)) (support (ψ false))) (s : Sparse logSpread (support (ψ true) ∪ support (ψ false))) :
    AreCoprime (σ := σ) p fun k => logWeight a b (ψ k) :=
  have k (x) : ∃ k, x ∉ graphTube a b (support (ψ k)) := not_forall.1 fun h => by
    obtain ⟨δ, m, l⟩ := h true
    obtain ⟨ε, n, k⟩ := h false
    exact k.ne (Flat.logGap_of_far (Flat.nearest_of_logGap s (.inl m) l ε (fun e => d.ne_of_mem m n (e ▸ rfl)) (.inr n)))
  ⟨fun k => isWeight_logWeight (h k).1 a b, fun _ => logWeight_le_one a b _, fun i g z => (k (g, z)).imp fun _ n => logWeight_eq_one n i, _,
    fun k => (h k).zerosIn x y, k⟩

namespace AreCoprime

variable (h : AreCoprime p B) (L : Label K P Δ H)
include h

theorem partition : ∀ᶠ 𝕜 in atTop, ∀ R g, ∀ᶠ u in atTop, ∀ᶠ i in σ.𝒰, ∀ η > 0, ∃ a : Bool → P → Cl, (∀ k, IsFn 𝕜 (a k)) ∧
    ∀ z : region P R, (∀ k, ‖a k z‖₊ ≤ size u i * B k i g z) ∧ ‖1 - ∑ k, a k z‖₊ ≤ η := by
  obtain ⟨X, h, d⟩ := h.zeros
  choose r _ l o n e using h
  choose μ m n using n
  obtain ⟨ν, -, u⟩ := exists_nef_add fun k => (tame_of_mem_powers (m k)).neg
  obtain ⟨t, e, q⟩ := ((eventually_all.2 e).and (eventually_gt_atTop 0)).exists
  have a (k) : IsNef fun (_ : σ) g z => ν.ω g z * r k g z := by convert (u k).isNef_ω.mul (n k) using 4; simp [mul_assoc]
  have c (g z) : Finset.univ.sup (ν.ω g z * r · g z) = ν.ω g z := let ⟨k, x⟩ := d (g, z)
    (Finset.sup_le fun k _ => mul_le_of_le_one_right' (l k g z)).antisymm (Finset.le_sup_of_le (Finset.mem_univ k) (by simp [o k _ x]))
  have s := splits_sup a (t := fun _ => t) (w := 3 * t) (fun _ => q.le) (by simp; linarith)
  simp only [c] at s
  filter_upwards [s] with 𝕜 s R g
  obtain ⟨v, lo⟩ := (ν.isMetric (σ := σ) (3 * t)).ge R g
  obtain ⟨w, hi⟩ := (ν.isMetric (σ := σ) (3 * t)).le R g
  obtain ⟨N, k⟩ := exists_nat_ge (-v)
  filter_upwards [eventually_ge_atTop (N + w)] with u b
  filter_upwards [s R g {fun _ : P => (ℓ : ℝ≥0)} (by simpa using Nef.ell (P := P) (𝕜 := 𝕜) 1 R), lo, hi, eventually_all.2 e, eventually_exponent_eq_add_sub q.le (show t ≤ 3 * t by linarith)]
    with i s lo hi e f η p
  replace hi (z : region P R) : size N i * ν.ω g z ^ expo (3 * t) i ≤ size u i := by grw [← b, size_add, ← hi z z.2]; rfl
  specialize s (fun _ => size N i) (by rw [size_natCast]; exact pow_mem (x := fun _ => (ℓ : ℝ≥0)) (Submonoid.subset_closure (by simp)) _) (η / size u i) (by simpa)
  obtain ⟨x, M, y, n, E⟩ := Submodule.mem_sup.1 <| @s 1 ⟨isFn_one, fun z m => by
    grw [Pi.mul_apply, ← Line.weight, ← lo z m, ← size_add]; simp; linarith⟩
  obtain ⟨a, m, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp ..).1 M
  refine ⟨a, fun k => (m k).1, fun z => ⟨fun k => ((m k).2 z z.2).trans ?_, ?_⟩⟩
  · grw [← hi z, ← e k g z, f]; exact le_of_eq (by simp only [Pi.mul_apply]; ring)
  · rw [show 1 - ∑ k, a k z = y z by simpa [Finsupp.sum_fintype, sub_eq_iff_eq_add'] using congrFun E.symm z]
    grw [n.2 z z.2, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hi z]; simp

variable {L} in
theorem le_mul (n : IsNef ρ) {s} (l : ∀ k, L.Le s (ρ * B k)) : L.Le s (ρ * B true * B false) := by
  lamination_instances P Δ H
  refine (Cuts.transfer (α := Unit) (s := fun _ => s) (fun _ => .var true) (fun _ => .var ()) (fun k => n.1.mul (h.isWeight k))
    (fun _ : Unit => (n.1.mul (h.isWeight true)).mul (h.isWeight false)) l ?_).elim fun s' p => (show s' () = s from p.2 ()) ▸ p.1 ()
  filter_upwards [n.schwarz, h.partition, ((Cuts.Models.var (L := L.toCuts) false).sub (.var true)).null (s := fun _ => s) (sub_self s) (ρ * B ·)]
    with 𝕜 schwarz part null
  filter_upwards [Cuts.shadow_obeys .., null] with x ⟨win, fn, sec⟩ null _ R t ε p
  obtain ⟨c, schwarz⟩ := schwarz R _ L.bounded
  obtain ⟨v, hi⟩ := (n.1.eventually_le R L.bounded).exists
  obtain ⟨u, part⟩ := Eventually.exists <| eventually_curry_iff.1 <| (IsStep.pi fun k => (h.isWeight k).step R).eventually L.bounded subset_closure
    (l := (atTop : Filter ℝ).curry (σ.𝒰 : Filter σ)) (fun u b => ∀ η > 0, ∃ a : Bool → P → Cl, (∀ k, IsFn 𝕜 (a k)) ∧
      ∀ z : region P R, (∀ k, ‖a k z‖₊ ≤ size u.1 u.2 * b k u.2 z) ∧ ‖1 - ∑ k, a k z‖₊ ≤ η) fun g _ => part R g
  obtain ⟨δ, d, e⟩ := exists_le_le 0 (t - v)
  filter_upwards [schwarz, hi, part, null R (δ - u - c), eventually_all.2 (sec · R)] with i schwarz hi part null sec
  have g := subset_closure (win i)
  obtain ⟨a, f, part⟩ := part _ (win i) (size δ i) (by simp)
  have m (k) : x.f i k ∈ Sec 𝕜 (region P R) fun z => 1 * ρ i (x.g i) z := Sec_mono le_rfl (fun z _ => by grw [one_mul, h.le_one, mul_one]) (sec k)
  specialize schwarz _ g 1 _ _ (sub_mem (m false) (m true)) null
  let y := a true * x.f i false + a false * x.f i true
  have near (k z) (m : z ∈ region P R) : ‖y z - x.f i k z‖₊ ≤ size δ i * (ρ i (x.g i) z * B k i (x.g i) z) := by
    rw [show y z - x.f i k z = a k z * (x.f i (!k) z - x.f i k z) + -((1 - ∑ k, a k z) * x.f i k z) by cases k <;> simp [y] <;> ring]
    refine (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le ?_ ?_)
    · grw [nnnorm_mul, (part ⟨z, m⟩).1, show ‖x.f i (!k) z - x.f i k z‖₊ = ‖(x.f i false - x.f i true) z‖₊ by cases k; exacts [NNReal.eq (norm_sub_rev _ _), rfl],
        schwarz z m]
      exact le_of_eq (by simp only [size_sub]; field_simp [size_ne_zero])
    · grw [nnnorm_neg, nnnorm_mul, (part ⟨z, m⟩).2, (sec k).2 z m]
  refine ⟨fun _ => y, fun _ => ⟨((f _).mul (fn _ _)).add ((f _).mul (fn _ _)), fun z m => le_mul_of_one_le_of_le (by simpa using p.le) ?_⟩, fun _ _ z m => ?_⟩
  · obtain ⟨k, o⟩ := h.one i (x.g i) z
    dsimp only
    grw [← sub_add_cancel (y z) (x.f i (!k) z), IsUltrametricDist.nnnorm_add_le_max, near _ z m, d, (sec _).2 z m]
    cases k <;> simp [o]
  · dsimp only; grw [near _ z m, h.le_one, hi _ g z m, e]; simp [← size_add]

theorem lat_inf (f : IsNefApproximable j ρ) : L.lat j (ρ * B true) ⊓ L.lat j (ρ * B false) = L.lat j (ρ * B true * B false) := by
  lamination_instances P Δ H
  refine le_antisymm (fun s m => ?_) (le_inf ?_ ?_)
  · obtain ⟨δ, p, k⟩ := Label.exists_mem_lat (x := fun _ => s) (j := fun _ => j) (ρ := (ρ * B ·)) (Bool.rec m.2 m.1)
    obtain ⟨τ, n, -, c⟩ := (IsNefApproximable.bulk (-δ / 2)).mul f (δ / 4) (by positivity)
    have l := h.le_mul n (s := s) fun b => Label.le_of_mem_lat (Label.lat_mono (Eventually.mono c fun i c g z => by
      refine (mul_assoc ..).ge.trans (mul_le_mul_left ?_ _)
      calc _ = size (-δ / 2) i * (bulk (-δ / 2) * ρ : σ → H → P → ℝ≥0) i g z := by simp [bulk, ← mul_assoc, ← size_add]
        _ ≤ _ := by grw [(c g z).1, ← mul_assoc, ← size_add, size_le_one.2 (by linarith), one_mul]) (k b))
    refine ⟨m.1.1, δ / 4 + -δ / 2, by linarith, l.mono fun _ => Eventually.mono c fun i c g _ z _ => ?_⟩
    simp only [Pi.mul_apply]; grw [(c g z).2]; simp [bulk, size_add, mul_assoc]
  all_goals refine Label.lat_mono (.of_forall fun i g z => ?_)
  exacts [mul_le_of_le_one_right' (h.le_one ..), mul_le_mul_left (mul_le_of_le_one_right' (h.le_one ..)) _]

theorem lat_le (g : ∀ τ ∈ [ρ, ρ * B true, ρ * B false, ρ * B true * B false], IsGood p j τ) : L.lat j ρ ≤ L.lat j (ρ * B true) ⊔ L.lat j (ρ * B false) := by
  obtain ⟨X, z, d⟩ := h.zeros
  obtain ⟨_, ⟨⟨W, rfl⟩, -⟩, l⟩ := ZerosIn.lat_le z d L
  simp only [List.forall_mem_cons] at g
  obtain ⟨a, b, c, d, -⟩ := g
  have ex {τ} (g : IsGood p j τ) := W.exact_pow L g one_pos
  have fair {τ} (g : IsGood p j τ) (n) := g.isNefApproximable_of_isGood.mul ((W.nef_line.isFair_of_nef 1).pow n)
  have up {τ} (g : IsGood p j τ) (c n s) := (W.line_sect c ▸ (W.sect c).raises L one_pos).lat (s := s) (j := j * W.line.cocycle 1 ^ n) (fair g n).near
  simp only [mul_assoc, ← pow_succ] at up
  intro s m
  obtain ⟨x, u, v⟩ := (ex a).exists_sub_mem (ex b) (ex c) (ex d) (fun _ _ => Sect.commute _ _ one_pos one_pos) (s := s)
    (fun S x => by simp only [mul_right_comm _ (B _) (_ ^ _), ← h.lat_inf L (fair a _)]; rfl)
    (fun S x m => by
      rcases m with m | m <;> exact Label.lat_mono (.of_forall fun i g z => mul_le_mul_left (mul_le_of_le_one_right' (h.le_one ..)) _) m)
    (by simp only [List.forall_mem_cons]
        exact ⟨fun S k m x n => Finset.card_erase_add_one m ▸ up b k _ x n, fun S k m x n => Finset.card_erase_add_one m ▸ up c k _ x n, nofun⟩)
    (by simpa using m) fun c => by
      have := l j ρ a (by simpa using up a c 0 s (by simpa using m))
      rw [iSup_bool_eq] at this
      obtain ⟨x, u, y, v, e⟩ := Submodule.mem_sup.1 this
      simp only [Finset.card_singleton, pow_one, mul_right_comm ρ (B _), ← e]
      exact ⟨x, u, by simpa using v⟩
  simpa using Submodule.add_mem_sup u v

end SteinbergRankThree.Bundles.AreCoprime
