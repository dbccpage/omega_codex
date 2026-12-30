import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.UltrapowerDescent
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.Moves
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.GenericPoints

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Laurent.Converse Lin.Sub Grand.Variety Sections
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped Pointwise

variable {k F K Ω : Type} [OpField k] [OpField F] [OpField K] [OpField Ω] [Consts k F] {j : k →ₒ K} {S : Sections k F}

variable (F Ω j) in
structure Points where
  i : K →ₒ Ω
  p : ℕ → F →+* Ω
  lies {T f} (v) : Lies T f → Lies (even '' T) (p v f)
  kernel (κ : Type) [Fintype κ] (V : κ → F) (u : κ → K) (δ ε : ℝ) : ∀ n > 0, excess k (n : ℕ) (.range V) ∅ < δ →
    (∀ (A : Matrix (Fin n) κ k) (y : F), ‖y‖ ≤ δ → (∀ c : κ → k, (∀ v, ∑ a, A v a * c a = 0) → y ∣ ∑ a, V a * emb k F (c a)) →
      ∃ z : K, ‖z‖ ≤ ε ∧ ∀ x : κ → K, (∀ v, ∑ a, ev (j (A v a)) * x a = 0) → z ∣ ∑ a, u a * x a) →
    ∃ z, ‖z‖ ≤ ε ∧ ∀ x : κ → Ω, (∀ v < n, ∑ a, p v (V a) * x a = 0) → z ∣ ∑ a, i (u a) * x a

structure Gens (M : Action S j) (J : ℕ) (δ ε : ℝ) where
  U : Set (F × F)
  [fintype : Fintype U]
  θ : F
  moved : S.Moved δ 1 U θ
  A : Set Site
  lies : ∀ t ∈ U, Lies A t
  γ : K
  c : U × Fin (J + 1) → K
  lies_γ : Lies (.range odd) γ
  lies_c : Lies (Set.range odd ∪ even '' A) c
  good : letI σ := ∑ a : U × Fin (J + 1), M.π 1 a.1.1.2 * (M.x ^ a.2.1 * M.y ^ (J - a.2)) * (γ * c a); 1 - ε - ε ≤ ‖σ‖ ∧ ∀ g, M.IsEnd g → Commute g σ

attribute [instance] Gens.fintype

namespace Points
variable (P : Points F Ω j) {M : Action S j} {J n z : ℕ} {δ δ' ε : ℝ} (Γ : Gens M J δ' ε) {α : Wild F K} {U U' : Set (F × F)} {θ θ' : F}

theorem commute {g : K} (l : Lies (.range odd) g) (v f) : Commute (P.p v f) (P.i g) :=
  ((P.lies v (Nominal.lies f)).apart (P.i.lies_iff.2 l) (odd_apart le_rfl).symm).commute

variable (M) in
def lift (d : ℕ) (t : F × F) : F × Ω := (t.1, P.i (M.π d t.2))

variable (n z) in
@[reducible] def stage : Stage F Ω where
  n := n
  z := z
  J := J
  p v := P.p v
  x := P.i M.x
  y := P.i M.y
  γ := P.i Γ.γ
  commute := M.commute.map _
  off _ _ := ⟨P.commute (M.lies_x.mono M.subset) .., P.commute (M.lies_y.mono M.subset) .., P.commute Γ.lies_γ ..⟩
  κ := Γ.U × Fin (J + 1)
  t a := P.lift M 1 a.1
  i a := a.2
  le a := a.2.is_le
  coeff a := P.i (Γ.c a)

theorem range_t : .range (P.stage n z Γ).t = P.lift M 1 '' Γ.U := by ext; simp

theorem fst_lift {d} : Prod.fst '' (P.lift M d '' U) = Prod.fst '' U := Set.image_image ..

theorem lift_mul {d d' a b} (h : S.Moved a d U θ) (l : S.Moved b d' U' θ') : P.lift M d '' U * P.lift M d' '' U' = P.lift M (d + d') '' (U * U') := by
  simp only [← Set.image2_mul, Set.image2_image_left, Set.image2_image_right, Set.image_image2]
  exact Set.image2_congr fun t m t' m' => by simp [lift, M.mul (h.mem t m) (l.mem t' m')]

variable [Serves k F] (steady : M.Steady α J ε) (den : M.HasSmall δ (2 * ε + ε)) (n0 : 0 < n)
include steady den n0

set_option linter.unusedSectionVars false

theorem rk_slack {a} (h : S.Moved a 4 U θ) (few : excess k n (Prod.fst '' U) ∅ < δ - a) : rk ((P.stage n z Γ).slack (P.lift M 4 '' U)) ≤ 2 * ε + ε := by
  have := h.finite.fintype
  obtain ⟨y, small, near⟩ := h.near
  obtain ⟨w, le, ker⟩ := P.kernel U (·.1.1) (M.π 4 ·.1.2) _ _ n n0 (Set.image_eq_range .. ▸ few) fun A y' l ker => by
    obtain ⟨w, p, q, le⟩ := exists_gcd (θ * y') y
    refine den (fun t : U => h.mem t t.2) A (y := w) (by linarith [rank_mul_le_right θ y']) fun c e => ?_
    convert dvd_sub ((Dvd.intro _ p).trans (mul_dvd_mul_left θ (ker c e)))
      ((Dvd.intro _ q).trans (Finset.dvd_sum (s := .univ) fun (t : U) _ => (near t t.2).mul_right (emb k F (c t)))) using 1
    simp [Finset.mul_sum, sub_mul, mul_assoc]
  refine le_trans ((rk_mono fun x m => ?_).trans (rk_line fun _ => w).le) le
  rw [Stage.slack, mem_slack, Set.image_image, Set.image_eq_range] at m
  obtain ⟨c, e⟩ := mem_familySpan.1 m
  obtain ⟨b, q⟩ := ker c fun v l => e (.inl ⟨v, l⟩)
  exact mem_line.2 ⟨b, fun u => q.symm.trans (e (.inr u))⟩

theorem exists_result [Algebra ℚ Ω] (cM : M.T.Countable) {V B O : Set F} {N : Set (F × F)} {G : Set K} {b d R R' : ℕ} {ζ η : ℝ} (port : Fin R ↪ Fin R') (mV : S.Movable δ' V)
    (mB : S.Movable δ' B) (mO : S.Movable δ' O) (mN : S.Moved δ' 1 N θ) (pos : 0 < δ') (δε : δ' ≤ ε) (δδ : 8 * δ' ≤ δ) (bJ : d + b ≤ J) (big : 3 * J < z)
    {Z : Set F} (fZ : Z.Finite) (VZ : V ⊆ Z) (NZ : N ⊆ Z ×ˢ Z) (oO : O ⊆ far Z) (oB : B ⊆ far (Z ∪ O)) (oA : ∀ f ∈ Z ∪ O ∪ B, Lies Γ.Aᶜ f)
    (fG : G.Finite) (one : 1 ∈ G) (ends : ∀ g ∈ G, M.IsEnd g) {All : Set F} (all : (O ∪ Prod.fst '' N) * (V * B * Prod.fst '' Γ.U) ⊆ All)
    (few : excess k n All ∅ ≤ δ') : letI A := P.stage n z Γ
    rk (A.code All (d + (J + (b + J)))) ≤ rk (A.code (O * (B * Prod.fst '' Γ.U)) (J + (b + J))) + ζ →
    (∀ a, ∀ g ∈ G, letI Y := A.words ((port a + 1 : ℕ) : ℤ) B b (P.i g); exc (times ((· ∘ Prod.snd) '' A.vals V d) Y) Y ≤ ζ) →
    Pigeons (A.vals V d) (Option (P.i '' G)) R η → η * (Fintype.card A.Cell * ‖A.γ‖) ≤ ζ →
    ∃ (T C : Set Site) (c : F), C.Countable ∧ Lies C c ∧ T.Countable ∧ (∀ t ∈ N, Lies T t.2) ∧ c ∈ S.sec 1 ∧ Lies Tᶜ c ∧ 1 - ε ≤ ‖c‖ ∧ Nonempty (Result Ω A.x A.y J R'
      (P.i '' ((fun t => M.π 1 t.2 * M.π 1 c) '' N)) (P.i '' G) (M.T ∪ even '' C ∪ even '' T) (even '' T) (6 * ζ + 13 * (11 * ε)) (5 * ζ)) := by
  intro code words pigeons small
  obtain ⟨V, θV, hV, rfl⟩ := mV
  obtain ⟨B, θB, hB, rfl, fB⟩ := mB.exists_far (fZ.union mO.finite) oB
  obtain ⟨O, θO, hO, rfl, fO⟩ := mO.exists_far fZ oO
  have down {Y Y' : Set F} (l : Y ⊆ Y') : ((far Y').prod (far Y') : Set (F × F)) ⊆ (far Y).prod (far Y) := Submonoid.prod_mono (far_anti l) (far_anti l)
  have fU : Γ.U ⊆ (far (Z ∪ Prod.fst '' O ∪ Prod.fst '' B)).prod (far (Z ∪ Prod.fst '' O ∪ Prod.fst '' B)) := fun t m =>
    (lies_prod.1 (Γ.lies t m)).imp (fun l f n => ⟨_, l, oA f n⟩) fun l f n => ⟨_, l, oA f n⟩
  have BU := hB.mul Γ.moved Set.subset_union_right fU
  have fBU := Submonoid.mul_subset fB (fU.trans (down Set.subset_union_left))
  have OU := hO.mul BU Set.subset_union_right fBU
  have VU := hV.mul OU VZ (Submonoid.mul_subset fO (fBU.trans (down Set.subset_union_left)))
  obtain ⟨⟨c, mc, bc, hc⟩, c', mc', -, hc'⟩ := And.intro hO.exists_one mN.exists_one
  have NZ' : Prod.fst '' N ⊆ Z := Set.image_subset_iff.2 fun _ m => (NZ m).1
  have hW := (hc'.mul hO (by simpa using (NZ mc').1) fO).union (mN.mul hc NZ' (Set.singleton_subset_iff.2 (fO mc)))
  have eW : Prod.fst '' ({(1, c')} * O ∪ N * {(1, c)}) = Prod.fst '' O ∪ Prod.fst '' N := by
    simp only [Set.image_union, fst_mul, Set.image_singleton, Set.singleton_one, one_mul, mul_one]
  have WU := hW.mul BU (eW.trans_subset (by grind)) fBU
  have allW : (Prod.fst '' O ∪ Prod.fst '' N) * (Prod.fst '' B * Prod.fst '' Γ.U) ⊆ All := by grw [← all, ← Set.subset_mul_right _ hV.one]
  have allV : Prod.fst '' V * (Prod.fst '' O * (Prod.fst '' B * Prod.fst '' Γ.U)) ⊆ All := by
    rintro _ ⟨v, m, _, ⟨o, m', u, l, rfl⟩, rfl⟩
    exact all ⟨o, .inl m', v * u, mul_assoc (G := Set F) .. ▸ Set.mul_mem_mul m l, (oO m' v (VZ m)).commute.left_comm u⟩
  obtain ⟨T, cT, new, old, dis⟩ : ∃ T : Set Site, T.Countable ∧ (∀ f ∈ Z, Lies T f) ∧ (∀ t ∈ B ∪ O, Lies Tᶜ t) ∧ Γ.A ⊆ Tᶜ := by
    have l := Set.union_subset (fB.trans (down Set.subset_union_left)) fO
    have f := hB.finite.union hO.finite
    obtain ⟨T, cT, new, old⟩ := exists_sites (Set.union_subset (Set.image_subset_iff.2 fun _ m => (l m).1) (Set.image_subset_iff.2 fun _ m => (l m).2))
      ((f.image Prod.fst).union (f.image Prod.snd)) fZ
    exact ⟨T ∩ Γ.Aᶜ, cT.mono Set.inter_subset_left, fun f m => (new f m).inter (oA f (.inl (.inl m))), fun t m =>
      (lies_prod.2 ⟨old _ (.inl ⟨t, m, rfl⟩), old _ (.inr ⟨t, m, rfl⟩)⟩).mono (by simp), fun _ a b => b.2 a⟩
  have oodd : Set.range odd ⊆ (even '' T)ᶜ := Grand.Transport.odd_subset
  have oev : even '' Tᶜ ⊆ (even '' T)ᶜ := Set.image_compl_subset even.injective
  have off {g} (l : Lies M.T g) : Lies (even '' T)ᶜ (P.i g) := P.i.lies_iff.2 (l.mono (M.subset.trans oodd))
  have term {t : F × F} (m : t.2 ∈ S.sec 1) (l : Lies Tᶜ t) : P.lift M 1 t ∈ (P.stage n z Γ).terms (lying Ω (even '' T)ᶜ) := Stage.mem_terms.2
    ⟨fun _ => (P.lies _ (lies_prod.1 l).1).mono oev, P.i.lies_iff.2 ((M.lies m (lies_prod.1 l).2).mono (Set.union_subset (M.subset.trans oodd) oev))⟩
  have plain {a d U θ} (h : S.Moved a d U θ) : P.lift M d '' U ⊆ (P.stage n z Γ).plain := Set.image_subset_iff.2 fun t m =>
    Stage.mem_plain.2 ⟨(M.commute_x (h.mem t m)).map P.i, (M.commute_y (h.mem t m)).map P.i⟩
  obtain ⟨σ, eσ, bσ, cσ⟩ : ∃ σ, (P.stage n z Γ).σ = P.i σ ∧ 1 - ε - ε ≤ ‖σ‖ ∧ ∀ g, M.IsEnd g → Commute g σ := ⟨_, by simp [Stage.σ, Stage.op, lift], Γ.good⟩
  have onto {a d U θ i r} {w : Ω} (h : S.Moved a d U θ) (l : d ≤ 4) (le : i ≤ J) (k : r ≤ ‖w‖) : ∃ t ∈ P.lift M d '' U, r - a - ε ≤ ‖t.2 * P.i M.y ^ i * w‖ := by
    obtain ⟨c, m, big, -⟩ := h.exists_one
    have := (steady.le_norm l (h.mem _ m) le).trans (P.i.rank_map _).ge
    rw [map_mul, map_pow] at this
    exact ⟨_, ⟨_, m, rfl⟩, le_trans (by dsimp only [lift] at this ⊢; linarith) (le_norm_mul ..)⟩
  obtain ⟨t₀, m₀, k₀⟩ := onto (i := b) hB (by simp) (by omega) (bσ.trans (P.i.rank_map σ).ge)
  obtain ⟨⟨t₁, m₁, k₁⟩, t₃, m₃, k₃⟩ := And.intro (onto hO (by simp) le_rfl k₀) (onto hW (by simp) le_rfl k₀)
  obtain ⟨t₂, m₂, k₂⟩ := onto (i := d) hV (by simp) (by omega) k₁
  have com {g a d U θ} (m : g ∈ G) (h : S.Moved a d U θ) : ∀ t ∈ P.lift M d '' U, Commute (P.i g) t.2 :=
    Set.forall_mem_image.2 fun t n => ((ends g m).π (h.mem t n)).map P.i
  let s : (P.stage n z Γ).Step (P.i '' G) R (11 * ε) ζ :=
    { B := P.lift M 1 '' B, V := P.lift M 1 '' V, N := P.lift M 1 '' O, N' := P.lift M 2 '' (N * {(1, c)}), W := P.lift M 2 '' ({(1, c')} * O ∪ N * {(1, c)})
      b, d, port a := (port a + 1 : ℕ), T := even '' T, countable := cT.image _
      finite := ((((hB.finite.image _).union (hV.finite.image _)).union (hO.finite.image _)).union (hW.finite.image _)).countable
      plain := Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset (plain hB) (plain hV)) (plain hO)) (plain hW))
        ((P.range_t Γ).trans_subset (plain Γ.moved))
      degree := by dsimp only; omega
      new := by
        rintro _ (⟨t, m, rfl⟩ | ⟨_, ⟨t, m, _, rfl, rfl⟩, rfl⟩) v
        exacts [P.lies _ (new _ (VZ ⟨t, m, rfl⟩)), P.lies _ (new _ (by simpa [lift] using (NZ m).1))]
      old := Set.union_subset (Set.image_subset_iff.2 fun t m => term (hB.mem t m) (old t (.inl m))) (Set.image_subset_iff.2 fun t m => term (hO.mem t m) (old t (.inr m)))
      lies := ⟨off M.lies_x, off M.lies_y, P.i.lies_iff.2 (Γ.lies_γ.mono oodd),
        fun a => P.i.lies_iff.2 ((Γ.lies_c.apply a).mono (Set.union_subset oodd ((Set.image_mono dis).trans oev))),
        fun a => term (Γ.moved.mem _ a.1.2) ((Γ.lies _ a.1.2).mono dis)⟩
      ends := Set.forall_mem_image.2 fun g m => ⟨off (ends g m).lies, (ends g m).x.map P.i, (ends g m).y.map P.i, eσ ▸ (cσ g (ends g m)).map P.i, com m hB⟩
      keeps := Set.forall_mem_image.2 fun g m t n => Stage.mem_terms.2 ⟨fun _ => Stage.mem_centralizer_singleton_iff_commute.2 (P.commute ((ends g m).lies.mono M.subset) ..).symm,
        Stage.mem_centralizer_singleton_iff_commute.2 (com m BU t (by rwa [P.range_t, P.lift_mul hB Γ.moved] at n))⟩
      one := P.fst_lift.ge hV.one
      onto := ⟨t₂, m₂, t₁, m₁, t₀, m₀, eσ ▸ le_trans (by linarith) k₂⟩
      sub := Set.image_mono Set.subset_union_right
      common := ⟨P.i (M.π 1 c'), ((congrArg (fun Y : Set (F × Ω) => Y * P.lift M 1 '' O) (Set.image_singleton (f := P.lift M 1) (a := (1, c'))).symm).trans (P.lift_mul hc' hO)).trans_subset
        (Set.image_mono Set.subset_union_left)⟩
      onto_W := ⟨t₃, m₃, t₀, m₀, eσ ▸ le_trans (by linarith) k₃⟩
      rank_slack_N_le := by
        rw [P.range_t, P.lift_mul hB Γ.moved, P.lift_mul hW BU]
        exact (P.rk_slack Γ steady den n0 WU (by grw [fst_mul, fst_mul, eW, allW]; linarith)).trans (by linarith)
      rank_slack_V_le := by
        rw [P.range_t, P.lift_mul hB Γ.moved, P.lift_mul hO BU, P.lift_mul hV OU]
        exact (P.rk_slack Γ steady den n0 VU (by simp only [fst_mul]; grw [allV]; linarith)).trans (by linarith)
      code_N := by
        rw [P.range_t]; simp only [fst_mul, fst_lift, eW]
        exact (rk_mono (Stage.code_mono allW (Nat.le_add_left ..))).trans code
      code_V := by
        rw [P.range_t]; simp only [fst_mul, fst_lift]
        exact (rk_mono (Stage.code_mono allV le_rfl)).trans code
      words a := Set.forall_mem_image.2 (by simpa only [fst_lift] using words a) }
  have := fG.to_subtype
  obtain ⟨C, cC, oC⟩ := exists_lies c
  obtain ⟨e, I, X, dis, zero, lies, oX, joins⟩ := s.exists_joins (by simpa only [s, fst_lift] using pigeons) small ⟨1, one, map_one _⟩
    (fun _ => Int.natCast_ne_zero.2 (Nat.succ_ne_zero _)) (cM.union (cC.image even))
  refine ⟨T, C, c, cC, oC, cT, fun t m => new _ (NZ m).2, hO.mem _ mc, (lies_prod.1 (old _ (.inr mc))).2, by linarith, ⟨⟨(e · s.port), fun b => (I b).image (port · + 1),
    (Finset.disjoint_image fun _ _ => by simp [Fin.val_inj]).2 dis, fun b => Finset.image_subset_iff.2 fun a _ => Finset.mem_Icc.2 ⟨by simp, (port a).2⟩,
    fun b => ?_⟩, X, fun b => lies b _, oX, ?_⟩⟩
  · refine (Polynomial.aeval_algHom_apply (e b).toIntAlgHom ..).trans (zero b _ fun a m => ?_)
    rw [map_prod, Finset.prod_apply]; exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ m) (by simp [s])
  convert joins using 1
  simp only [s, Set.mul_singleton, Set.image_image]
  exact Set.image_congr fun t m => congrArg P.i (M.mul (mN.mem t m) (hO.mem _ mc)).symm

end Points
end FormsAsCovers.Rate.Match
