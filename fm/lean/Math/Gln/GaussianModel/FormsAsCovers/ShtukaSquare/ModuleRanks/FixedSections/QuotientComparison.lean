import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ApproximateIsomorphism
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FittingLemma

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Fixed
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal
variable {𝔻 𝔼 R R₂ Λ : Type} [AddCommGroup 𝔻] [AddCommGroup 𝔼] [Ring R] [Ring R₂] [Ring Λ] {G : Gauge Λ} {k : ℕ} {𝓢 : Graded 𝔻 R₂} {𝓡 : Graded 𝔼 R} {B : SubquotientModule₂ 𝔻 R₂ Λ}
  {𝔞 : Set (𝔻 × R₂)} {𝔟 : Fin k → Set (𝔻 × R₂)} {E : 𝔻} {σ u : R₂} {χ : Fin k → R₂} {𝓓 : Finset 𝔼} {ρ : SubquotientModule₂ 𝔼 R Λ → ℝ≥0∞}

theorem quot_near {N : SubquotientModule₂ 𝔼 R Λ} {I J} (r : IsLipschitz 𝓡 G 𝓓 ρ) (h : N.Over 𝓡) (i : N.Stable 𝓡 I) (j : N.Stable 𝓡 J) (le : J ≤ N.top) :
    ρ (N.quot I) ≤ ρ (N.quot J) + ∑ t ∈ 𝓓, G (J t) (N.bot t ⊔ I t) := by
  refine (r.ext (N := N.quot I) (A := J) (h.quot i) j le).trans ((add_comm ..).trans_le (add_le_add (le_of_eq_of_le ?_ (r.quot_le (N := N.quot J) (A := I) (h.quot j) i))
    ((r.le ((h.sub j).quot i)).trans (Finset.sum_le_sum fun t _ => G.mono_left (h.sub j).part_le))))
  simp only [SubquotientModule₂.quot, sup_right_comm N.bot I]

theorem sum_le_of_parts {V : Type} [AddCommGroup V] [Module Λ V] {X A I : Submodule Λ V} {J : Fin k → Submodule Λ V} (s : V →ₗ[Λ] V) (f : Fin k → V →ₗ[Λ] V) (sub : ∀ i, I ≤ J i)
    (mem : ∀ i, ∀ η ∈ A, f i η ∈ X) (self : ∀ i, ∀ η ∈ A, s η - f i η ∈ J i) (other : ∀ i j, j ≠ i → ∀ η ∈ A, f i η ∈ J j) :
    ∑ i, G X (J i) ≤ ∑ i, G X (A.map s ⊔ J i) + G X I := by
  rw [← G.pi (fun _ => X) J, ← G.pi (fun _ => X) fun i => A.map s ⊔ J i]
  refine (G.triangle _ (X.map (.pi fun _ => .id) ⊔ pi .univ J) _).trans (add_le_add (G.anti_right fun ξ m => ?_) ?_); swap
  · rw [G.sup_self, G.map_left]; exact G.anti_right fun _ m i _ => sub i m
  have this (i) : ∃ η ∈ A, ξ i - s η ∈ J i := by
    obtain ⟨_, ⟨η, x, rfl⟩, v, y, e⟩ := mem_sup.1 (m i trivial)
    exact ⟨η, x, eq_sub_of_add_eq' e ▸ y⟩
  choose η top near using this
  refine mem_sup.2 ⟨_, ⟨∑ i, f i (η i), sum_mem fun i _ => mem i _ (top i), rfl⟩, _, fun i _ => ?_, add_sub_cancel ..⟩
  change ξ i - ∑ j, f j (η j) ∈ J i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sub_sub, ← sub_add_sub_cancel (ξ i) (s (η i)) (f i (η i))]
  exact sub_mem (add_mem (near i) (self i _ (top i))) (sum_mem fun j m => other j i (Finset.ne_of_mem_erase m).symm _ (top j))

theorem sum_len_le (h : B.Over 𝓢) (sub : ∀ i, 𝔞 ⊆ 𝔟 i) (mσ : σ ∈ 𝓢.sec E) (mχ : ∀ i, χ i ∈ 𝓢.sec E) (self : ∀ i, (E, σ - χ i) ∈ 𝔟 i) (other : ∀ i j, j ≠ i → (E, χ i) ∈ 𝔟 j) (D) :
    ∑ i, (B.cut (𝔟 i)).len G D ≤ ∑ i, (B.cut ({(E, σ)} ∪ 𝔟 i)).len G D + (B.cut 𝔞).len G D := by
  have e (𝔞) : (B.cut 𝔞).len G D = G (B.part D) (B.ideal 𝔞 B.top D ⊔ B.bot D) := congrArg _ (sup_comm ..)
  have mem (i) := Graded.mem_sub (p := (E, χ i)) (mχ i) D
  simp only [e, SubquotientModule₂.ideal_union, SubquotientModule₂.ideal_singleton, sup_assoc]
  refine sum_le_of_parts _ (fun i => B.act (D - E) D (χ i)) (fun i => sup_le_sup_right (B.ideal_mono (sub i) le_rfl) _) (fun i _ => h.mem_part (mem i))
    (fun i η x => mem_sup_left ?_) fun i j ne _ x => mem_sup_left (SubquotientModule₂.mem_ideal (other i j ne) rfl x)
  rw [← LinearMap.sub_apply, ← h.map_sub (Graded.mem_sub (p := (E, σ)) mσ D) (mem i)]; exact SubquotientModule₂.mem_ideal (self i) rfl x

theorem len_cut (𝔞 D) : (B.cut 𝔞).len G D = G (B.ideal {(0, 1)} B.top D) (B.bot D ⊔ B.ideal 𝔞 B.top D) := by rw [SubquotientModule₂.ideal_singleton, sub_zero]; rfl

theorem len_near (𝔞 𝔣 D) : (B.cut 𝔞).len G D ≤ (B.cut 𝔣).len G D + G (B.ideal 𝔣 B.top D) (B.bot D ⊔ B.ideal 𝔞 B.top D) := by
  rw [len_cut, len_cut]; exact (G.triangle ..).trans (add_le_add le_rfl (le_of_sup G (sup_le (le_sup_of_le_right le_sup_left) le_sup_left)))

theorem cut_near {p : 𝔼 → 𝔻} {y : R → R₂} {𝔣} (r : IsLipschitz 𝓡 G 𝓓 ρ) (h : B.Over 𝓢) (maps : 𝓡.Maps 𝓢 p fun _ _ => y) (a : 𝓢.IsIdeal 𝔞)
    (stable : (B.along p y).Stable 𝓡 fun t => B.ideal 𝔣 B.top (p t)) :
    ρ ((B.cut 𝔣).along p y) ≤ ρ ((B.cut 𝔞).along p y) + ∑ t ∈ 𝓓, G (B.ideal 𝔞 B.top (p t)) (B.bot (p t) ⊔ B.ideal 𝔣 B.top (p t)) :=
  quot_near r (h.pull maps) stable ((h.ideal a h.top).pull maps) fun _ => (h.ideal_le a.subset).trans h.part_le

theorem le_sum_rank {p : 𝔼 → 𝔻} {y y' : R → R₂} (r : IsLipschitz 𝓡 G 𝓓 ρ) (h : B.Over 𝓢) (pos : k ≠ 0) (maps : 𝓡.Maps 𝓢 p fun _ _ => y) (maps' : 𝓡.Maps 𝓢 p fun _ _ => y')
    (a : 𝓢.IsIdeal 𝔞) (b : ∀ i, 𝓢.IsIdeal (𝔟 i)) (mσ : σ ∈ 𝓢.sec E) (mχ : ∀ i, χ i ∈ 𝓢.sec E) (mu : u ∈ 𝓢.sec 0) (sum : (E, σ - ∑ i, χ i * u) ∈ 𝔞)
    (kill : ∀ i, ∀ q ∈ 𝔟 i, (E + q.1, χ i * q.2) ∈ 𝔞) (comm : ∀ i t, ∀ s ∈ 𝓡.sec t, χ i * y s = y' s * χ i) :
    ρ ((B.cut 𝔞).along p y') ≤ ∑ i, ρ ((B.cut (𝔟 i)).along (p · - E) y) + ∑ t ∈ 𝓓, (B.cut ({(E, σ)} ∪ 𝔞)).len G (p t) := by
  have low : 𝓡.Maps 𝓢 (p · - E) fun _ _ => y := ⟨maps.toIsRep, fun m => by simpa using maps.mem m⟩
  have j (i) := (h.ideal (b i) h.top).pull low
  have mem (i D) := Graded.mem_sub (p := (E, χ i)) (mχ i) D
  let f t : (Fin k → B.V) →ₗ[Λ] B.V := ∑ i, B.act (p t - E) (p t) (χ i) ∘ₗ .proj i
  have val (t ξ) : f t ξ = ∑ i, B.act (p t - E) (p t) (χ i) (ξ i) := LinearMap.sum_apply ..
  have hom : ((B.along (p · - E) y).quots fun i t => B.ideal (𝔟 i) B.top (p t - E)).IsHom ((B.cut 𝔞).along p y') 𝓡 f := by
    refine ⟨(h.pull low).quots j, (h.cut a).pull maps', fun m => ?_, fun {t ξ} _ m => ?_, fun {s t x ξ} m _ => ?_⟩ <;> simp only [val]
    · exact mem_sup_left (sum_mem fun i _ => h.top (mem i _) _ (m i trivial))
    · refine sum_mem fun i _ => (?_ : B.bot (p t - E) ⊔ B.ideal (𝔟 i) B.top (p t - E) ≤ (B.bot (p t) ⊔ B.ideal 𝔞 B.top (p t)).comap (B.act (p t - E) (p t) (χ i))) (m i trivial)
      refine sup_le (fun _ z => mem_sup_left (h.bot (mem i _) _ z)) (SubquotientModule₂.ideal_le_iff.2 fun q x η z => mem_comap.2 ?_)
      rw [h.act_act (mem i _) (Graded.mem_sub ((b i).subset x) _)]; exact mem_sup_right (SubquotientModule₂.mem_ideal (kill i q x) (sub_sub ..).symm z)
    refine Set.mem_of_eq_of_mem (sub_eq_zero.2 ?_) (zero_mem _)
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (h.act_act (mem i _) (low.mem m) _).trans (by rw [comm i _ x m, ← h.act_act (maps'.mem m) (mem i _)])
  refine (r.le_hom hom).trans (add_le_add (r.quots (h.pull low) pos j).le ((r.le (hom.tgt.quot hom.stable)).trans (Finset.sum_le_sum fun t _ =>
    G.mono (map_le_iff_le_comap.2 fun _ => h.mem_part (maps'.mem (𝓡.one_mem' t))) (sup_le (le_sup_of_le_left le_sup_left) ?_))))
  rw [SubquotientModule₂.ideal_union, SubquotientModule₂.ideal_singleton]
  refine sup_le ?_ (le_sup_of_le_left le_sup_right)
  rintro _ ⟨ξ, x, rfl⟩
  rw [← sub_self (p t - E)] at mu
  refine mem_sup.2 ⟨_, mem_sup_right (SubquotientModule₂.mem_ideal sum rfl x), _, mem_sup_left ⟨fun _ => B.act _ _ u ξ, fun _ _ => h.top mu _ x, rfl⟩, ?_⟩
  have m (i) := Graded.mul_mem' (mem i (p t)) mu
  simp [val, h.map_sub (Graded.mem_sub (p := (E, σ)) mσ _) (sum_mem fun i _ => m i), h.map_sum _ m, h.act_act (mem _ _) mu]

end FormsAsCovers.Blur.ModuleRanks.Fixed
