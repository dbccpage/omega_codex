import Gln.GaussianModel.RationalPoints.Smearing.RationalSubbundle
import Gln.GaussianModel.RationalPoints.SharpPoints.Sections
import Gln.GaussianModel.RationalPoints.Scalars.Maps

noncomputable section
namespace GaussianFoundations.Points.Smear
open Lin.Sub Sheaf Rules Filter Topology Limit
variable {L L' : Lin} [World L] [World L'] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} (Λ : Flat c L') (ψ : Bump Z)
  {X : ℕ → L.Sub ι} {Y : L'.Sub ι} {w : ℕ}

theorem approximates : (Dom c).Approximates := fun ι _ A Y b a y p => by
  obtain ⟨X, m, x, l⟩ := c.approximates a.1.1 y p
  obtain ⟨S, d, s, o⟩ := On.exists_countable a.1.2
  obtain ⟨T, t, n, o'⟩ := exists_on_union S X
  obtain ⟨g, e, f⟩ := exists_copy s t c.σ.countable n
  refine ⟨perm g X, ⟨⟨c.alg_perm.2 m, On.mono (On.copy o' e) (Set.union_subset d f.subset_compl_left)⟩, by simpa⟩, by simpa, ?_⟩
  rwa [ht_perm g x, ← On.fixed o e, Emb.dist_eq, On.fixed o e]

theorem limit_sections_own_factor (w) (X : ℕ → L.Sub ι) : Λ.To (fun n => c.σ.Γ w (sheaf (X n))) (Λ.lim fun n => c.σ.Γ w (sheaf (X n))) :=
  Λ.to_lim_of_neutral fun _ => c.C.neutral (c.σ.const_Γ ..)

def limPart (w : ℕ) (X : ℕ → L.Sub ι) : L'.Sub ι := rem (Λ.emb (c.K w ψ)) (Λ.lim fun n => c.σ.Γ w (sheaf (X n)))

theorem to_part (w) (X : ℕ → L.Sub ι) : Λ.To (fun n => part c ψ w (X n)) (limPart Λ ψ w X) :=
  ((limit_sections_own_factor Λ w X).sup ((Λ.to_emb _).left ι)).comap _

theorem acts : Λ.Acts fun _ => emb c ψ := fun ι _ X Y t m => Λ.exists_lim <| .of_near fun ε p => by
  obtain ⟨C, h⟩ := t.tame (ε / 3) (by positivity)
  obtain ⟨b, q, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const (show 0 < ε / 3 by positivity)).eventually_ge_atTop C)).exists
  obtain ⟨w, r, k⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (b * ε)).eventually_le_const (show 0 < ε / 3 by positivity))).exists
  have : ∀ᶠ n in hyperfilter ℕ, ∃ A, dist (part c ψ w A) (emb c ψ (X n)) ≤ ε := h.mono fun n ⟨B, x, d, e⟩ => by
    obtain ⟨A, a, y, f⟩ := approximates (m n) x q.le
    have := ht_nonneg y; have := dist_nonneg (x := A) (y := X n)
    simp only [id, div_one] at l e
    have u : ht A ≤ b * ε := by nlinarith
    have v : dist A (X n) ≤ 2 * ε / 3 := by nlinarith
    refine ⟨A, ?_⟩
    grw [dist_triangle _ (emb c ψ A), dist_part ψ a r, (emb c ψ).dist_eq a (m n), u]; linarith
  obtain ⟨A, h⟩ := this.choice
  exact ⟨_, (to_part Λ ψ w A).tame, h⟩

def Off : Class L' := Λ.K ⊓ (Bdl ⊓ On c.σ.sitesᶜ)

variable {Λ} in
theorem exists_optimal (h : Off Λ Y) : ∃ X, Λ.Optimal X Y ∧ ∀ n, Dom c (X n) :=
  (Λ.exists_optimal_off h.1 h.2.1 c.σ.countable h.2.2).imp fun _ h => ⟨h.1, fun n => ⟨⟨h.1.alg n, h.2 n⟩, h.1.bdl n⟩⟩

def smear : PartialRankEmbedding (Off Λ) L' := (acts Λ ψ).emb.restrict fun _ _ _ h => (exists_optimal h).imp fun _ h => ⟨h.1.lim, h.2⟩

variable {Λ}

theorem to_smear (t : Λ.To X Y) (h : ∀ n, Dom c (X n)) : Λ.To (fun n => emb c ψ (X n)) (smear Λ ψ Y) := (acts Λ ψ).to_emb t h

theorem smear_const (h : Λ.C Y) (o : On c.σ.sitesᶜ Y) : smear Λ ψ Y = Y := by
  obtain ⟨X, t, h⟩ := Λ.exists_const_off h c.σ.countable o
  refine (to_smear ψ t fun n => ⟨⟨c.alg_of_const (h n).1, (h n).2⟩, c.finiteHeight_of_const (h n).1⟩).unique ?_
  simpa only [emb_const ψ (h _).1 (h _).2]

theorem on_smear {S : Set Site} (h : Off Λ Y) (s : S.Countable) (d : Disjoint S c.σ.sites) (o : On Sᶜ Y) : On Sᶜ (smear Λ ψ Y) := by
  obtain ⟨X, t, o⟩ := Λ.exists_optimal_off h.1 h.2.1 (s.union c.σ.countable) (by simpa using On.inter o h.2.2)
  exact Λ.on_of_to (to_smear ψ t.lim fun n => ⟨⟨t.alg n, On.mono (o n) (by simp)⟩, t.bdl n⟩) fun n =>
    On.mono (on_emb ψ (o n)) (Set.union_subset d.subset_compl_left (by simp))

theorem exists_smear_eq {a : ℝ} (h : Off Λ Y) (s : SlopesGe 0 ⊥ Y a) : ∃ w U, 0 < w ∧ Λ.C U ∧ smear Λ ψ Y = rem (Λ.emb (c.K w ψ)) U := by
  obtain ⟨X, t, d⟩ := exists_optimal h
  obtain ⟨w, p, l⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 - a))).exists
  refine ⟨w, _, p, ⟨_, limit_sections_own_factor Λ w X, fun _ => c.σ.const_Γ ..⟩, (eq_of_le_of_rk_le ((to_part Λ ψ w X).le (to_smear ψ t.lim d) fun _ => part_le_emb ψ p) ?_).symm⟩
  rw [tendsto_nhds_unique (to_part Λ ψ w X).tendsto_rk (((t.tendsto_h0 w).sub (t.tendsto_h0 (w - 1))).congr fun n => (rk_part ψ (d n) p).symm),
    (smear Λ ψ).rk_eq h, s.h0_eq (isSubbundlePair_bot h.2.1) (by linarith), s.h0_eq (isSubbundlePair_bot h.2.1) (by linarith), rk_bot]
  linarith

theorem Γ_le_lift {f : Frame c} (h : Λ.Off (axis f) Y) : Λ.Γ (axis f) Y ≤ lift (Λ.emb f.Φ) (Λ.emb (c.K f.k ψ)) (smear Λ ψ Y) := by
  obtain ⟨X, t, o, g⟩ := Λ.exists_optimal_Γ _ h
  have s := to_smear ψ t.lim fun n => ⟨⟨t.alg n, On.mono (o n).2 (by simp)⟩, t.bdl n⟩
  have u := ((Λ.to_emb (packAlong ι f.Φ)).inf ((((s.map (low f.k ι)).sup ((Λ.to_emb (c.K f.k ψ)).left ι)).reindex (.prodComm ..)).comap .fst)).map .snd
  rw [Hom.map_packAlong] at u
  refine g.le u fun n => ?_
  obtain ⟨ρ, r⟩ := exists_rem c ψ (Nat.cast_pos.1 f.pos)
  rw [axis_Γ (o n) (t.bdl n), Axis.put, axis_Φ]
  exact pack_mono (comap_mono _ (r.rem_le_iff.1 (part_le_emb ψ (Nat.cast_pos.1 f.pos))))

variable {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] [Module k L'.M] [Scalars k L'] [Λ.emb.KeepsScalars k]

instance : (Off Λ).HasScalars k := by unfold Off; infer_instance

instance : (smear Λ ψ).KeepsScalars k := ⟨fun a => ⟨Class.scalar _ a, smear_const ψ (Class.scalar _ a) (Class.scalar _ a)⟩⟩

end GaussianFoundations.Points.Smear
