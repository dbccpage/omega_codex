import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.DisjointDivisorInvertible
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SymmetricSections

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)

local notation "I" => ℕ × ℕ × ℕ

theorem eventually_matrices {P : Type} {d : ℕ} [FormsAsCovers.Graph.Meets d P] {W : Counted P} {ψ a} (m : W.monos.Mono ψ a) : ∀ᶠ A in W.models, ∀ n, ψ ∈ (A.piece n).V → ∀ Y : A.model.Over,
    Tendsto (fun i => Y.embed (Y.change.hom (emb (Op W.Ω) W.F (a i)))) late (Y.nearby (W.val · ψ)) := (W.eventually_quot m).mono fun A quot n mem Y V v => by
  have w := ((A.piece n).chart.toPadding.change Y.change).tendsto_sections _ (Y.eventually_nearby (n := n) (Q := fun G => G ⟨ψ, mem⟩) ⟨{⟨ψ, mem⟩}, by simp⟩ v)
  rw [← zero_add fun G : Val _ => G _] at w
  obtain ⟨U, u, w⟩ := Near.Diagonal.eventually_lmul (A.piece n).chart.variety w
  refine ((quot n mem).eventually_mem u).mono fun i k => (A.piece n).chart.variety.x_mem_sections (φ := ⟨ψ, mem⟩) (fun _ => le_rfl) w k _
    (Submodule.subset_span ⟨_, ⟨_, ⟨_, rfl, ?_⟩, rfl⟩, rfl⟩)
  refine ((A.piece n).chart.variety.commute_x _ _).eq.symm.trans ((congrArg (· * _) ((A.piece n).x _)).trans ?_)
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]; simp

variable {F P : Type} [OpField F] [Divisors P] {d n₀ : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H}
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {x : ℕ → F} {D : P → ℝ} {φ : X.E n₀}

theorem NearSectionPair.Trivial.exists_diagonal (R : T.Trivial L) (h : T.IsEven L) (big : 0 < X.vol (T.deg 1)) (c : Grand.Limit.IsConvex D) (m : ∀ l, x l ∈ S.fixedElements T.reserved)
    (t : Tendsto (T.ι <| x ·) late (Y.nearby D)) {p : ℕ → Prop} (k : ∀ᶠ l in late, p l) :
    ∃ i : I → ℕ, (∀ q, p (i q)) ∧ S.IsMirrored (QuaternionForms.move T.free (mk₃ (x <| i ·))) ∧ Tendsto (T.ι <| x <| i ·) tripleUltrafilter (Y.nearby D) := by
  have : (Y.nearby D).IsCountablyGenerated := ((Y.hasBasis_nearby D).to_hasBasis (p' := fun _ : ℕ => True) (s' := fun n => {a | Y.IsNearly (1 / (n + 1)) D a})
    (fun _ p => (exists_nat_one_div_lt p).imp fun _ l => ⟨trivial, fun _ => .mono l.le le_rfl⟩) fun _ _ => ⟨_, Nat.one_div_pos_of_nat, le_rfl⟩).isCountablyGenerated
  obtain ⟨j, t, k⟩ := exists_seq_forall_of_frequently (k.frequently.filter_mono t.le_comap)
  rw [tendsto_comap_iff] at t
  obtain ⟨ℓ, m, top⟩ := ((R.eventually_slow h big c (m <| j ·) t T.off_free).and
    (eventually_countable_forall.2 fun n => Yoneda.eventually_slow ((eventually_ge_atTop n).mono fun _ l => .of_forall fun _ => l))).exists
  exact ⟨(j <| ℓ ·), fun _ => k _, m, t.comp (tendsto_atTop.2 top)⟩

variable (T) in
def NearSectionPair.AreMatrices (φ : X.E n₀) (x : ℕ → F) : Prop := ∀ ⦃p : ℕ → Prop⦄, (∀ᶠ l in late, p l) → ∃ i : I → ℕ, (∀ q, p (i q)) ∧ T.IsMonomial φ (mk₃ (x <| i ·))

omit [Serves Y.C F] in
theorem NearSectionPair.AreMatrices.hasPoles (h : T.AreMatrices φ x) {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {ψ : F → B.E}
    (val : ∀ x : I → F, N.Φ (QuaternionForms.move T.free (mk₃ x)) = UltraPower.mk tripleUltrafilter (ψ <| x ·)) {m}
    (deep : ∀ ε > 0, ∀ᶠ l in late, ∃ t ∈ B.ring, ψ (x l) * t ∈ B.ring ∧ 1 - ε ≤ B.depth m (ψ (x l) * t) ∧ B.depth m t ≤ ε)
    (le : ∀ p, X.val n₀ p φ ≤ D p) (c) : N.HasPoles c m D := fun ε p => by
  obtain ⟨r, below⟩ := c.below
  obtain ⟨η, z, few⟩ := exists_pos_mul_lt p (|r| + 1)
  obtain ⟨i, k, mono⟩ := h (deep η z)
  choose t mem int near small using k
  let s : B.seqs I := ⟨t, B.mem_seqs.2 mem⟩
  let g : B.seqs I := ⟨_, B.mem_seqs.2 int⟩
  refine ⟨1, _, fun _ => ⟨_, N.splits.mem_ring.2 (N.splits.isLocal s)⟩, ⟨_, N.splits.mem_ring.2 (N.splits.isLocal g)⟩, ?_, fun _ => ⟨mono.mirrored, wideSec_mono le mono.mem⟩, ?_, ?_⟩
  · have l : B.rank tripleUltrafilter m g ∈ Set.Icc (1 - η) 1 := isClosed_Icc.mem_of_tendsto (b := tripleUltrafilter.1) (B.tendsto_depth m fun q => ψ (x (i q)) * t q)
      (.of_forall fun q => ⟨near q, (B.depth_mem ..).2.trans (Laurent.rank_le_one _)⟩)
    refine le_trans ?_ (congrArg norm (N.splits.loc_mk g)).ge
    exact sub_le_comm.1 ((below m g).2.trans ((mul_le_mul (le_abs_self r) (sub_le_comm.1 l.1) (sub_nonneg.2 l.2) (abs_nonneg r)).trans (le_trans (by gcongr; simp) few.le)))
  · rw [Fin.sum_univ_one, val, ← RingHom.map_mul]; exact (norm_eq_zero.2 (sub_self _)).trans_le p.le
  have l : B.rank tripleUltrafilter m s ∈ Set.Icc 0 η := isClosed_Icc.mem_of_tendsto (B.tendsto_depth m t) (.of_forall fun q => ⟨(B.depth_mem ..).1, small q⟩)
  grw [Mx.rk_le_sum, Fin.sum_univ_one, Fintype.sum_unique]
  exact ((congrArg norm (N.splits.loc_mk s)).trans_le ((below m s).1.trans ((mul_le_mul (le_abs_self r) l.2 l.1 (abs_nonneg r)).trans (le_trans (by gcongr; simp) few.le))))

end FormsAsCovers.Summit.Prime.Yoneda
