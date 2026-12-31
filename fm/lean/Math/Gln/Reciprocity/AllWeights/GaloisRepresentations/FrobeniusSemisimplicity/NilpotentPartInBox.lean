import Gln.Reciprocity.FontaineMazur.Local.Transport.Multiplicity

noncomputable section

open NumberField Real Filter MeasureTheory Function FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Transport

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {q : ℕ} {B : Base} {r w : ℕ}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)]
  {𝔔 : Ideal (𝓞 Ω)} {s : Situation T.toSites q} {j : ℕ → ℕ} {ε : ℝ} {D : Radii B}
  [∀ k, Module B.Adic (C k)] [∀ s : Situation T.toSites q, s.scale.Moderate C] {Φ : ∀ k, Module.End B.Adic (C k)}
  {y : ∀ k, Pt K → G.points.Point (C k × AdicReg B r k)} {h : ℝ} {Y : ∀ k, Pt K → G.points.Point (AdicReg B r k × RealReg r h k)}
  {ι : InfinitePlace B.E} {U : K → Matrix (Fin r) (Fin r) ℂ} {φ : ℕ → Pt K} {a : 𝓞 B.E} {n : ℕ}

open scoped Matrix ComplexOrder Polynomial

theorem exists_mul_pow_of_normal {A : Matrix (Fin r) (Fin r) ℂ} (normal : Aᴴ * A = A * Aᴴ) (n : ℕ) :
    ∃ X, X * A ^ (n + 2) = A ^ (n + 1) := by
  obtain ⟨e, idem, eq⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {A ^ (n + 2)})
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (eq.le (Ideal.subset_span (Set.mem_singleton _)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (eq.ge (Ideal.subset_span (Set.mem_singleton e)))
  have h0 : A ^ (n + 1 + 1) * (1 - e) = 0 := by
    change A ^ (n + 2) * (1 - e) = 0
    rw [← hb, mul_assoc, idem.mul_one_sub_self, mul_zero]
  have h1 : A * (1 - e) = 0 := mul_eq_zero_of_normal normal h0
  have h2 : A * e = A := by
    rw [mul_sub, mul_one, sub_eq_zero] at h1
    exact h1.symm
  refine ⟨A ^ (n + 1) * c, ?_⟩
  rw [mul_assoc, hc, pow_succ, mul_assoc, h2]

theorem pow_apply_last {S M : Type} [CommRing S] [AddCommGroup M] [Module S M] {f : Module.End S M} {α : S} {n : ℕ}
    (nil : (f - α • 1) ^ (n + 2) = 0) (i : ℕ) (x : M) :
    (f ^ i) (((f - α • 1) ^ (n + 1)) x) = α ^ i • ((f - α • 1) ^ (n + 1)) x := by
  have h0 : (f - α • 1) (((f - α • 1) ^ (n + 1)) x) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ', nil, LinearMap.zero_apply]
  generalize ((f - α • 1) ^ (n + 1)) x = u at h0
  have h1 : f u = α • u := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h0
    exact h0
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ' f, Module.End.mul_apply, ih, map_smul, h1, smul_smul, pow_succ]

namespace FarBoxes

variable (Z : FarBoxes T q w R)

theorem pow_mem_box (per : T.IsFrobeniusPeriod s (fun k => acts k R) 𝔔 Φ y) (far : ∀ k, Z.start k ≤ s.u k) (E : s.Model G) (fits : Fits D)
    (stable : ∀ c, periodMap per E c ∈ (Z.system far E).box D →
      periodMap per E (E.map (fun k => (Φ k).toAddMonoidHom) c) ∈ (Z.system far E).box D)
    (n : ℕ) (c) (mem : periodMap per E c ∈ (Z.system far E).box D) :
    periodMap per E (E.map (fun k => ((Φ k - algebraMap _ B.Adic a • 1) ^ n).toAddMonoidHom) c) ∈ (Z.system far E).box D := by
  set α := algebraMap _ B.Adic a with hα
  let M (i : ℕ) : E.El C →+ E.El C := E.map fun k => ((Φ k - α • 1) ^ i).toAddMonoidHom
  have M_succ (i : ℕ) (c) : M (i + 1) c = E.map (fun k => (Φ k).toAddMonoidHom) (M i c) - (fun _ : ℕ => α) • M i c := by
    rw [← times_apply, times, ← E.sub_map]
    exact (E.map_map _ (by simp [pow_succ']) c).symm
  change periodMap per E (M n c) ∈ _
  induction n with
  | zero => rw [show M 0 c = c from E.id_map c]; exact mem
  | succ i ih =>
    rw [M_succ, map_sub, periodMap_smul]
    exact sub_mem (stable _ ih) ((Z.system far E).const_smul_mem fits a ih)

theorem smul_pow_mem_box (per : T.IsFrobeniusPeriod s (fun k => acts k R) 𝔔 Φ y) (fine : Z.IsFineBox s j ε D ι U Y)
    (far : ∀ k, Z.start k ≤ s.u k) (E : s.Model G) (fits : Fits D) (deg : ∀ k, (φ k).u = j k * log q)
    (nil : ∀ k, (Φ k - algebraMap _ B.Adic a • 1) ^ (n + 2) = 0)
    (stable : ∀ c, periodMap per E c ∈ (Z.system far E).box D →
      periodMap per E (E.map (fun k => (Φ k).toAddMonoidHom) c) ∈ (Z.system far E).box D)
    {g : Pt K} (nonneg : 0 ≤ g.u) (unitary : U g.sheet ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (moves : ∀ c, periodMap per E c ∈ (Z.system far E).box D →
      ∃ z, HasCoordinates j Y φ per E c z ∧ HasCoordinates (j · + 1) Y (φ · * g) per E c z)
    (c) (mem : periodMap per E c ∈ (Z.system far E).box D) :
    (fun k => algebraMap _ B.Adic a ^ j k) • periodMap per E (E.map (fun k => ((Φ k - algebraMap _ B.Adic a • 1) ^ (n + 1)).toAddMonoidHom) c) ∈
      (Z.system far E).box (D + ε • growth q B w - Pi.single ι h) := by
  obtain ⟨act, -, laws⟩ := fine.exists_act E
  have above (k : ℕ) : s.u k ≤ (s.point k * φ k).u := by simp [deg]; positivity
  replace laws := laws _ above
  have boxes (i : ℕ) := Z.pow_mem_box (a := a) per far E fits stable i c mem
  set α := algebraMap _ B.Adic a with hα
  let M (i : ℕ) : E.El C →+ E.El C := E.map fun k => ((Φ k - α • 1) ^ i).toAddMonoidHom
  have M_succ (i : ℕ) (c) : M (i + 1) c = E.map (fun k => (Φ k).toAddMonoidHom) (M i c) - (fun _ : ℕ => α) • M i c := by
    rw [← times_apply, times, ← E.sub_map]
    exact (E.map_map _ (by simp [pow_succ']) c).symm
  have M_last (c) : M (n + 2) c = 0 := by simp only [M, nil]; exact E.zero_map c
  have sub {c c' z z'} : HasCoordinates j Y φ per E c z → HasCoordinates j Y φ per E c' z' →
      HasCoordinates j Y φ per E (c - c') (z - z') := fun ⟨m, e, h⟩ ⟨m', e', h'⟩ =>
    ⟨m - m', by simp only [map_sub, e, e'], by simpa only [E.pair_sub_pair] using sub_mem h h'⟩
  have zero {z} : HasCoordinates j Y φ per E 0 z → z = 0 := fun ⟨m, e, h⟩ => by
    rw [map_zero, map_zero, map_acts_eq_zero] at e
    exact fine.graph E deg (e ▸ h)
  have scalar {c z} : HasCoordinates j Y φ per E c z →
      HasCoordinates j Y φ per E ((fun _ : ℕ => α) • c) (act (B.emb a ι • 1) z) := fun ⟨m, e, h⟩ => by
    refine ⟨_, ?_, (laws m z).1 a h⟩
    calc _ = (fun _ : ℕ => α) • E.map (fun k => acts k R (T.gal (φ k).sheet)) m := E.map_comm (fun k => acts_smul k R _ α) m
      _ = _ := by rw [e, ← periodMap_smul]; exact congrArg _ (E.map_comm (by simp) c)
  obtain ⟨z, hz, -⟩ := moves c mem
  have key (i : ℕ) :
      HasCoordinates j Y φ per E (M i c) (act (((exp (w / 2 * g.u) : ℂ) • U g.sheet - B.emb a ι • 1) ^ i) z) := by
    induction i with
    | zero => rw [show M 0 c = c from E.id_map c, pow_zero, map_one]; exact hz
    | succ i ih =>
      rw [M_succ, pow_succ' _ i, map_mul, map_sub act]
      refine sub ?_ (scalar ih)
      obtain ⟨z', same, m, e, mem'⟩ := moves (M i c) (boxes i)
      obtain rfl := sub_eq_zero.1 (zero (sub_self (M i c) ▸ sub same ih))
      refine ⟨_, ?_, (laws m _).2 g nonneg (by simp only [mul_assoc]; exact mem')⟩
      rw [E.map_map (fun k => (Φ k ^ (j k + 1)).toAddMonoidHom) (by simp [pow_succ]) (M i c), ← e]
      exact E.map_map _ (by simp [acts_acts]) m
  obtain ⟨X, hX⟩ := exists_mul_pow_of_normal (A := (exp (w / 2 * g.u) : ℂ) • U g.sheet - B.emb a ι • 1) (by
    have : Commute (U g.sheet)ᴴ (U g.sheet) := unitary.1.trans unitary.2.symm
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    exact Commute.sub_left (.smul_left (.sub_right (this.smul_right _) (.smul_right (.one_right _) _)) _)
      (.smul_left (.one_left _) _)) n
  have last : act (((exp (w / 2 * g.u) : ℂ) • U g.sheet - B.emb a ι • 1) ^ (n + 1)) z = 0 := by
    rw [← hX, map_mul]
    exact (congrArg (act X) (zero (M_last c ▸ key (n + 2)))).trans (map_zero _)
  obtain ⟨m, e, box⟩ := key (n + 1)
  rw [last] at box
  have small := (Z.mem_box far E).2 (fine.kernel E deg box)
  have eq : E.map (fun k => (Φ k ^ j k).toAddMonoidHom) (M (n + 1) c) = (fun k => α ^ j k) • M (n + 1) c :=
    E.map_comm (fun k x => pow_apply_last (nil k) (j k) x) c
  rw [e, eq, periodMap_smul] at small
  exact small

end FarBoxes

end FontaineMazurTheory.Local.Transport
